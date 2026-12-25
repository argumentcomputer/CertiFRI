import CryptixProofs.CertiFRI.Theory.Oracle.Simulate

/-!
# Answering an oracle coordinate by coordinate

Let every answer type of an oracle be a product of coordinates, `Y' x ≃ ∀ i : Fin (n x), B x i`.
The *coordinate oracle* `SplitAns B` answers the query `⟨x, i⟩` with a value in `B x i`, each
coordinate as an independent query. A computation against the coordinate oracle is run against
the original oracle by `merge e`: the query `⟨x, i⟩` becomes the query `x`, read back through
coordinate `i` of `e`. Several coordinates of the same `x` are then answered by one query of the
original oracle.

The coordinates of a uniform answer are independent and uniform, so this loses nothing:

* `expect_merge`: from the empty logs, the expectation of a function of the result is the same
  for `c` against the coordinate oracle and for `merge e c` against the original oracle.
* `Outcome.of_merge`: every outcome of `merge e c` is an outcome of `c`, with every coordinate
  answer of the coordinate log read off the final log of the original oracle (`CoordsOf`).

The proof reveals all coordinates of a query at once on the side of the coordinate oracle:
adding fresh queries to the log does not change the distribution of a result
(`expect_dummy`, `avgOver_expect`), and the answers to all coordinates of one query, as nested
averages, are the uniform average over `∀ i, B x i` (`avgOver_ofFn`).
-/

namespace Cryptix.CertiFRI.Oracle

namespace OracleComp

variable {X : Type} {Y : X → Type} {α : Type}

section Avg

variable [∀ x, Fintype (Y x)]

/-- The nested average over the answers to the queries `qs`, each answer appended to the log. -/
noncomputable def avgOver (F : Log Y → ℝ) : List X → Log Y → ℝ
  | [], l => F l
  | q :: qs, l => (∑ v : Y q, avgOver F qs (l ++ [⟨q, v⟩])) / Fintype.card (Y q)

/-- The log that answers the queries `q i` with `w i`, in order. -/
def ofFnLog {k : ℕ} (q : Fin k → X) (w : ∀ i, Y (q i)) : Log Y :=
  List.ofFn fun i => ⟨q i, w i⟩

/-- **The nested average over the answers to `q 0, …, q (k - 1)` is the average over all
families of answers.** -/
theorem avgOver_ofFn (F : Log Y → ℝ) :
    ∀ {k : ℕ} (q : Fin k → X) (l : Log Y),
      avgOver F (List.ofFn q) l =
        (∑ w : ∀ i, Y (q i), F (l ++ ofFnLog q w)) / Fintype.card (∀ i, Y (q i))
  | 0, q, l => by
    simp only [List.ofFn_zero, avgOver, ofFnLog, List.append_nil, Finset.univ_unique,
      Finset.sum_singleton, Fintype.card_unique, Nat.cast_one, div_one]
  | k + 1, q, l => by
    rw [List.ofFn_succ, avgOver]
    have hrest : ∀ v : Y (q 0), avgOver F (List.ofFn fun i => q i.succ) (l ++ [⟨q 0, v⟩]) =
        (∑ w : ∀ i : Fin k, Y (q i.succ), F (l ++ [⟨q 0, v⟩] ++ ofFnLog (fun i => q i.succ) w)) /
          Fintype.card (∀ i : Fin k, Y (q i.succ)) := fun v =>
      avgOver_ofFn F (fun i => q i.succ) _
    simp only [hrest]
    let e := Fin.consEquiv fun i : Fin (k + 1) => Y (q i)
    have hcard : Fintype.card (∀ i, Y (q i)) =
        Fintype.card (Y (q 0)) * Fintype.card (∀ i : Fin k, Y (q i.succ)) := by
      rw [← Fintype.card_prod]
      exact (Fintype.card_congr e).symm
    rw [hcard, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (Fintype.card (Y (q 0)) : ℝ)]
    congr 1
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    congr 1
    simp only [ofFnLog, List.ofFn_succ, List.append_assoc, List.singleton_append, e,
      Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]

end Avg

section Lazy

variable [DecidableEq X] [∀ x, Fintype (Y x)]

/-- The expectation of a function of the result depends on the log only through its lookups. -/
theorem expect_congr_log (h : α → ℝ) :
    ∀ (c : OracleComp Y α) {l₁ l₂ : Log Y}, (∀ x, l₁.dlookup x = l₂.dlookup x) →
      expect (fun a _ => h a) c l₁ = expect (fun a _ => h a) c l₂
  | .pure _, _, _, _ => rfl
  | .queryBind x k, l₁, l₂, hl => by
    cases hx : l₁.dlookup x with
    | some y =>
      rw [expect_queryBind_of_lookup hx, expect_queryBind_of_lookup ((hl x).symm.trans hx)]
      exact expect_congr_log h (k y) hl
    | none =>
      rw [expect_queryBind_of_fresh hx, expect_queryBind_of_fresh ((hl x).symm.trans hx)]
      refine congrArg (· / _) (Finset.sum_congr rfl fun y _ => expect_congr_log h (k y) ?_)
      intro x'
      rw [List.dlookup_append, List.dlookup_append, hl x']

variable [∀ x, Nonempty (Y x)]

omit [DecidableEq X] in
private theorem card_ne_zero' (x : X) : (Fintype.card (Y x) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- **A fresh query whose answer is not read changes nothing**: averaging over the answer to a
fresh query `q` added to the log gives the expectation from the log without it. -/
theorem expect_dummy (h : α → ℝ) :
    ∀ (c : OracleComp Y α) (l : Log Y) (q : X), l.dlookup q = none →
      (∑ v : Y q, expect (fun a _ => h a) c (l ++ [⟨q, v⟩])) / Fintype.card (Y q) =
        expect (fun a _ => h a) c l
  | .pure a, l, q, _ => by
    simp only [expect_pure, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (card_ne_zero' q)
  | .queryBind x k, l, q, hq => by
    cases hx : l.dlookup x with
    | some y =>
      have hsum : ∀ v : Y q, expect (fun a _ => h a) (.queryBind x k)
          (l ++ [(⟨q, v⟩ : Sigma Y)]) =
            expect (fun a _ => h a) (k y) (l ++ [(⟨q, v⟩ : Sigma Y)]) := fun v => by
        refine expect_queryBind_of_lookup ?_ _ k
        rw [List.dlookup_append, hx, Option.some_or]
      rw [Finset.sum_congr rfl fun v _ => hsum v, expect_queryBind_of_lookup hx]
      exact expect_dummy h (k y) l q hq
    | none =>
      by_cases hxq : x = q
      · subst hxq
        have hsum : ∀ v : Y x, expect (fun a _ => h a) (.queryBind x k)
            (l ++ [(⟨x, v⟩ : Sigma Y)]) = expect (fun a _ => h a) (k v)
              (l ++ [(⟨x, v⟩ : Sigma Y)]) := fun v => by
          refine expect_queryBind_of_lookup ?_ _ k
          rw [List.dlookup_append, hx, Option.none_or, List.dlookup_cons_eq]
        rw [Finset.sum_congr rfl fun v _ => hsum v, expect_queryBind_of_fresh hx]
      · have hsum : ∀ v : Y q, expect (fun a _ => h a) (.queryBind x k)
            (l ++ [(⟨q, v⟩ : Sigma Y)]) =
              (∑ y, expect (fun a _ => h a) (k y) (l ++ [(⟨q, v⟩ : Sigma Y)] ++ [⟨x, y⟩])) /
                Fintype.card (Y x) := fun v => by
          refine expect_queryBind_of_fresh ?_ _ k
          rw [List.dlookup_append, hx, Option.none_or, List.dlookup_cons_ne _ _ hxq,
            List.dlookup_nil]
        have hih : ∀ y : Y x, expect (fun a _ => h a) (k y) (l ++ [⟨x, y⟩]) =
            (∑ v : Y q,
              expect (fun a _ => h a) (k y) (l ++ [(⟨x, y⟩ : Sigma Y)] ++ [⟨q, v⟩])) /
                Fintype.card (Y q) := fun y => by
          refine (expect_dummy h (k y) (l ++ [⟨x, y⟩]) q ?_).symm
          rw [List.dlookup_append, hq, Option.none_or,
            List.dlookup_cons_ne _ _ (Ne.symm hxq), List.dlookup_nil]
        have hswap : ∀ (v : Y q) (y : Y x),
            expect (fun a _ => h a) (k y) (l ++ [(⟨q, v⟩ : Sigma Y)] ++ [⟨x, y⟩]) =
              expect (fun a _ => h a) (k y) (l ++ [(⟨x, y⟩ : Sigma Y)] ++ [⟨q, v⟩]) :=
          fun v y => by
          refine expect_congr_log h (k y) fun z => ?_
          simp only [List.dlookup_append]
          by_cases hz : z = x
          · subst hz
            rw [List.dlookup_cons_ne _ _ hxq, List.dlookup_cons_eq, hx]
            simp
          · by_cases hzq : z = q
            · subst hzq
              rw [List.dlookup_cons_eq, List.dlookup_cons_ne _ _ (Ne.symm hxq), hq]
              simp
            · rw [List.dlookup_cons_ne _ (⟨x, y⟩ : Sigma Y) hz, List.dlookup_cons_ne _ (⟨q, v⟩ : Sigma Y) hzq]
        rw [Finset.sum_congr rfl fun v _ => hsum v, expect_queryBind_of_fresh hx,
          Finset.sum_congr rfl fun y _ => hih y]
        simp only [hswap, Finset.sum_div, div_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
        rw [mul_comm]

/-- **Fresh queries whose answers are not read change nothing**: the nested average over the
answers to distinct fresh queries of the expectation is the expectation. -/
theorem avgOver_expect (h : α → ℝ) (c : OracleComp Y α) :
    ∀ (qs : List X) (l : Log Y), qs.Nodup → (∀ q ∈ qs, l.dlookup q = none) →
      avgOver (expect (fun a _ => h a) c) qs l = expect (fun a _ => h a) c l
  | [], _, _, _ => rfl
  | q :: qs, l, hnd, hfresh => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [avgOver]
    have hrest : ∀ v : Y q, avgOver (expect (fun a _ => h a) c) qs (l ++ [⟨q, v⟩]) =
        expect (fun a _ => h a) c (l ++ [⟨q, v⟩]) := fun v => by
      refine avgOver_expect h c qs _ hnd'.2 fun q' hq' => ?_
      have hne : q' ≠ q := fun he => hnd'.1 (he ▸ hq')
      rw [List.dlookup_append, hfresh q' (List.mem_cons_of_mem q hq'), Option.none_or,
        List.dlookup_cons_ne _ _ hne, List.dlookup_nil]
    simp only [hrest]
    exact expect_dummy h c l q (hfresh q List.mem_cons_self)

end Lazy

/-! ## The coordinate oracle -/

section Split

variable {X' : Type} {Y' : X' → Type} {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}

/-- The coordinate oracle: the query `⟨x, i⟩` is answered with coordinate `i` of an answer
to `x`. -/
abbrev SplitAns (B : (x : X') → Fin (n x) → Type) : (Σ x, Fin (n x)) → Type :=
  fun p => B p.1 p.2

/-- Run a computation against the coordinate oracle on the original oracle: the query `⟨x, i⟩`
asks `x` and reads coordinate `i` of the answer. -/
def merge (e : ∀ x, Y' x ≃ ∀ i, B x i) : OracleComp (SplitAns B) α → OracleComp Y' α
  | .pure a => .pure a
  | .queryBind p k => .queryBind p.1 fun y => merge e (k (e p.1 y p.2))

theorem queryBound_merge (e : ∀ x, Y' x ≃ ∀ i, B x i) :
    ∀ (c : OracleComp (SplitAns B) α) (m : ℕ), c.QueryBound m → (merge e c).QueryBound m
  | .pure _, _, _ => trivial
  | .queryBind _ _, 0, h => h.elim
  | .queryBind p k, m + 1, h => fun y => queryBound_merge e (k (e p.1 y p.2)) m (h _)

variable [DecidableEq X']

/-- Every coordinate answer of the log `l` of the coordinate oracle is read off the answer the
log `L` of the original oracle gives. -/
def CoordsOf (e : ∀ x, Y' x ≃ ∀ i, B x i) (L : Log Y') (l : Log (SplitAns B)) : Prop :=
  ∀ x i v, l.dlookup ⟨x, i⟩ = some v → ∃ y, L.dlookup x = some y ∧ e x y i = v

/-- The log of the coordinate oracle holds every coordinate of exactly the answers of `L`. -/
def AllCoords (e : ∀ x, Y' x ≃ ∀ i, B x i) (L : Log Y') (l : Log (SplitAns B)) : Prop :=
  ∀ x i, l.dlookup ⟨x, i⟩ = (L.dlookup x).map fun y => e x y i

theorem coordsOf_nil (e : ∀ x, Y' x ≃ ∀ i, B x i) : CoordsOf e [] ([] : Log (SplitAns B)) :=
  fun _ _ _ h => by simp at h

theorem dlookup_append_single {Z : Type} {W : Z → Type} [DecidableEq Z] {l : Log W} {z : Z}
    (w : W z) (hz : l.dlookup z = none) : (l ++ [(⟨z, w⟩ : Sigma W)]).dlookup z = some w := by
  rw [List.dlookup_append, hz, Option.none_or, List.dlookup_cons_eq]

theorem dlookup_append_single_ne {Z : Type} {W : Z → Type} [DecidableEq Z] {l : Log W} {z z' : Z}
    (w : W z) (h : z' ≠ z) : (l ++ [(⟨z, w⟩ : Sigma W)]).dlookup z' = l.dlookup z' := by
  rw [List.dlookup_append, List.dlookup_cons_ne _ _ h, List.dlookup_nil, Option.or_none]

/-- **Every outcome of `merge e c` is an outcome of `c`**, with the coordinate answers of the
final coordinate log read off the final log of the original oracle. -/
theorem Outcome.of_merge (e : ∀ x, Y' x ≃ ∀ i, B x i) :
    ∀ (c : OracleComp (SplitAns B) α) (L : Log Y') (l : Log (SplitAns B)) (a : α) (L' : Log Y'),
      CoordsOf e L l → Outcome (merge e c) L a L' → ∃ l', Outcome c l a l' ∧ CoordsOf e L' l'
  | .pure a₀, L, l, a, L', hc, h => by
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h
    exact ⟨l, ⟨rfl, rfl⟩, hc⟩
  | .queryBind ⟨x, i⟩ k, L, l, a, L', hc, h => by
    change Outcome (.queryBind x fun y => merge e (k (e x y i))) L a L' at h
    cases hx : L.dlookup x with
    | some y =>
      rw [outcome_queryBind_of_lookup hx] at h
      cases hl : l.dlookup ⟨x, i⟩ with
      | some v =>
        obtain ⟨y', hy', rfl⟩ := hc x i v hl
        rw [hx] at hy'
        cases hy'
        obtain ⟨l', h₁, h₂⟩ := Outcome.of_merge e _ L l a L' hc h
        exact ⟨l', (outcome_queryBind_of_lookup hl k a l').mpr h₁, h₂⟩
      | none =>
        have hc' : CoordsOf e L (l ++ [⟨⟨x, i⟩, e x y i⟩]) := by
          intro x' i' v hv
          by_cases hp : (⟨x', i'⟩ : Σ x, Fin (n x)) = ⟨x, i⟩
          · cases hp
            rw [dlookup_append_single _ hl] at hv
            cases hv
            exact ⟨y, hx, rfl⟩
          · rw [dlookup_append_single_ne _ hp] at hv
            exact hc x' i' v hv
        obtain ⟨l', h₁, h₂⟩ := Outcome.of_merge e _ L _ a L' hc' h
        exact ⟨l', (outcome_queryBind_of_fresh hl k a l').mpr ⟨_, h₁⟩, h₂⟩
    | none =>
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx _ a L').mp h
      have hl : l.dlookup ⟨x, i⟩ = none := by
        cases hl : l.dlookup ⟨x, i⟩ with
        | none => rfl
        | some v =>
          obtain ⟨y', hy', -⟩ := hc x i v hl
          rw [hx] at hy'
          cases hy'
      have hc' : CoordsOf e (L ++ [⟨x, y⟩]) (l ++ [⟨⟨x, i⟩, e x y i⟩]) := by
        intro x' i' v hv
        by_cases hp : (⟨x', i'⟩ : Σ x, Fin (n x)) = ⟨x, i⟩
        · cases hp
          rw [dlookup_append_single _ hl] at hv
          cases hv
          exact ⟨y, dlookup_append_single _ hx, rfl⟩
        · rw [dlookup_append_single_ne _ hp] at hv
          obtain ⟨y', hy', hv'⟩ := hc x' i' v hv
          refine ⟨y', ?_, hv'⟩
          rw [List.dlookup_append, hy', Option.some_or]
      obtain ⟨l', h₁, h₂⟩ := Outcome.of_merge e _ _ _ a L' hc' hy
      exact ⟨l', (outcome_queryBind_of_fresh hl k a l').mpr ⟨_, h₁⟩, h₂⟩

/-- The coordinates of `x` with their answers `w`, as a log of the coordinate oracle. -/
def coordLog (x : X') (w : ∀ i, B x i) : Log (SplitAns B) :=
  ofFnLog (Y := SplitAns B) (fun i : Fin (n x) => (⟨x, i⟩ : Σ x, Fin (n x))) w

theorem dlookup_coordLog_self (x : X') (w : ∀ i, B x i) (i : Fin (n x)) :
    (coordLog x w).dlookup ⟨x, i⟩ = some (w i) := by
  unfold coordLog ofFnLog
  refine List.mem_dlookup ?_ ?_
  · rw [List.NodupKeys, List.keys, List.map_ofFn]
    exact List.nodup_ofFn.mpr fun a b h => by
      simpa using h
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem dlookup_coordLog_ne (x : X') (w : ∀ i, B x i) {x' : X'} (i : Fin (n x')) (h : x' ≠ x) :
    (coordLog x w).dlookup ⟨x', i⟩ = none := by
  rw [List.dlookup_eq_none]
  unfold coordLog ofFnLog
  rw [List.keys, List.map_ofFn]
  intro hm
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
  exact h (congrArg Sigma.fst hj).symm

variable [∀ x, Fintype (Y' x)] [∀ x i, Fintype (B x i)] [∀ x i, Nonempty (B x i)]

/-- **Merging coordinates preserves expectations**: when the coordinate log holds every
coordinate of exactly the answers of the log of the original oracle, the expectation of a
function of the result is the same for `c` and for `merge e c`. -/
theorem expect_merge (e : ∀ x, Y' x ≃ ∀ i, B x i) (h : α → ℝ) :
    ∀ (c : OracleComp (SplitAns B) α) (L : Log Y') (l : Log (SplitAns B)), AllCoords e L l →
      expect (fun a _ => h a) (merge e c) L = expect (fun a _ => h a) c l
  | .pure _, _, _, _ => rfl
  | .queryBind ⟨x, i⟩ k, L, l, hall => by
    change expect _ (.queryBind x fun y => merge e (k (e x y i))) L = _
    cases hx : L.dlookup x with
    | some y =>
      have hl : l.dlookup ⟨x, i⟩ = some (e x y i) := by rw [hall, hx, Option.map_some]
      rw [expect_queryBind_of_lookup hx, expect_queryBind_of_lookup hl]
      exact expect_merge e h _ L l hall
    | none =>
      rw [expect_queryBind_of_fresh hx]
      have hfresh : ∀ q ∈ List.ofFn (fun j : Fin (n x) => (⟨x, j⟩ : Σ x, Fin (n x))),
          l.dlookup q = none := by
        intro q hq
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
        rw [hall, hx, Option.map_none]
      have hnd : (List.ofFn fun j : Fin (n x) => (⟨x, j⟩ : Σ x, Fin (n x))).Nodup :=
        List.nodup_ofFn.mpr fun a b hab => by simpa using hab
      rw [← avgOver_expect h _ _ l hnd hfresh, avgOver_ofFn]
      have hcard : Fintype.card (∀ j : Fin (n x), SplitAns B ⟨x, j⟩) = Fintype.card (Y' x) :=
        (Fintype.card_congr (e x)).symm
      rw [hcard]
      congr 1
      rw [← Equiv.sum_comp (e x)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hl : (l ++ coordLog x (e x y)).dlookup ⟨x, i⟩ = some (e x y i) := by
        rw [List.dlookup_append, hfresh _ (List.mem_ofFn.mpr ⟨i, rfl⟩), Option.none_or,
          dlookup_coordLog_self]
      change _ = expect _ (.queryBind ⟨x, i⟩ k) (l ++ coordLog x (e x y))
      rw [expect_queryBind_of_lookup hl]
      refine expect_merge e h _ _ _ fun x' i' => ?_
      by_cases hx' : x' = x
      · subst hx'
        rw [List.dlookup_append, hfresh _ (List.mem_ofFn.mpr ⟨i', rfl⟩), Option.none_or,
          dlookup_coordLog_self, dlookup_append_single _ hx, Option.map_some]
      · rw [List.dlookup_append, dlookup_coordLog_ne _ _ _ hx', Option.or_none, hall,
          dlookup_append_single_ne _ hx']

/-- **Merging coordinates preserves probabilities** of events of the result, from the empty
logs. -/
theorem prob_merge (e : ∀ x, Y' x ≃ ∀ i, B x i) (E : α → Prop) (c : OracleComp (SplitAns B) α) :
    prob (fun a _ => E a) (merge e c) [] = prob (fun a _ => E a) c [] := by
  classical
  unfold prob
  exact expect_merge e (fun a => if E a then 1 else 0) c [] [] fun _ _ => rfl

end Split

end OracleComp

end Cryptix.CertiFRI.Oracle
