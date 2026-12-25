import CryptixProofs.CertiFRI.Theory.Oracle.Prob

/-!
# Relabelling the queries of an oracle computation

`c.mapQueries φ ψ` asks the query `φ x` of another oracle wherever `c` asks `x`, and reads the
answer back with `ψ x`. When `φ` is injective and every `ψ x` is a bijection, the relabelled
computation, run against a lazily sampled random oracle, has the distribution of `c`: a query of
`c` is fresh exactly when its image is, and a uniform answer to `φ x` read back by `ψ x` is a
uniform answer to `x`.

* `relabelLog φ ψ l`: the log the relabelled computation keeps, the entry `⟨x, y⟩` of `l` as
  `⟨φ x, (ψ x).symm y⟩`.
* `dlookup_relabelLog`: looking up `φ x` in the relabelled log is looking up `x` in `l`.
* `expect_mapQueries`, `prob_mapQueries`: expectations and probabilities of the relabelled
  computation from the relabelled log are those of `c` from `l`, for the event read through the
  relabelling of the final log.

A reduction that answers some queries of an adversary by queries of another oracle under an
injective translation (the Merkle queries of the byte-level verifier as the Merkle queries of the
field-level model, `P3/ByteLink.lean`) loses nothing on those queries.
-/

namespace Cryptix.CertiFRI.Oracle

namespace OracleComp

variable {X X' : Type} {Y : X → Type} {Y' : X' → Type} {α : Type}

/-- Answer each query `x` of `c` by the query `φ x` of another oracle, reading the answer back
with `ψ x`. -/
def mapQueries (φ : X → X') (ψ : ∀ x, Y' (φ x) → Y x) : OracleComp Y α → OracleComp Y' α
  | .pure a => .pure a
  | .queryBind x k => .queryBind (φ x) fun y => mapQueries φ ψ (k (ψ x y))

theorem run_mapQueries (φ : X → X') (ψ : ∀ x, Y' (φ x) → Y x) (G : ∀ x', Y' x') :
    ∀ c : OracleComp Y α, (mapQueries φ ψ c).run G = c.run fun x => ψ x (G (φ x))
  | .pure _ => rfl
  | .queryBind x k => by
    simp only [mapQueries, run_queryBind]
    exact run_mapQueries φ ψ G _

theorem queryBound_mapQueries (φ : X → X') (ψ : ∀ x, Y' (φ x) → Y x) :
    ∀ (c : OracleComp Y α) (n : ℕ), c.QueryBound n → (mapQueries φ ψ c).QueryBound n
  | .pure _, _, _ => trivial
  | .queryBind _ _, 0, h => h.elim
  | .queryBind x _, n + 1, h => fun y => queryBound_mapQueries φ ψ _ n (h (ψ x y))

/-- The log of the relabelled computation: the entry `⟨x, y⟩` as `⟨φ x, (ψ x).symm y⟩`. -/
def relabelLog (φ : X → X') (ψ : ∀ x, Y' (φ x) ≃ Y x) (l : Log Y) : Log Y' :=
  l.map fun e => ⟨φ e.1, (ψ e.1).symm e.2⟩

theorem relabelLog_append (φ : X → X') (ψ : ∀ x, Y' (φ x) ≃ Y x) (l : Log Y) (x : X)
    (y : Y' (φ x)) :
    relabelLog φ ψ l ++ [⟨φ x, y⟩] = relabelLog φ ψ (l ++ [⟨x, ψ x y⟩]) := by
  simp [relabelLog]

variable [DecidableEq X] [DecidableEq X']

/-- **Looking up a relabelled query.** -/
theorem dlookup_relabelLog {φ : X → X'} (hφ : Function.Injective φ) (ψ : ∀ x, Y' (φ x) ≃ Y x)
    (x : X) : ∀ l : Log Y, (relabelLog φ ψ l).dlookup (φ x) = (l.dlookup x).map (ψ x).symm
  | [] => rfl
  | ⟨x', y'⟩ :: l => by
    by_cases hx : x' = x
    · subst hx
      simp only [relabelLog, List.map_cons, List.dlookup_cons_eq, Option.map_some]
    · have hφx : φ x ≠ φ x' := fun h => hx (hφ h).symm
      rw [List.dlookup_cons_ne _ ⟨x', y'⟩ (Ne.symm hx)]
      simp only [relabelLog, List.map_cons]
      rw [List.dlookup_cons_ne _ _ hφx]
      exact dlookup_relabelLog hφ ψ x l

variable [∀ x, Fintype (Y x)] [∀ x', Fintype (Y' x')]

/-- **Relabelling preserves expectations.** The expectation of `f` over the relabelled
computation from the relabelled log is the expectation, over `c` from `l`, of `f` at the
relabelled final log. -/
theorem expect_mapQueries {φ : X → X'} (hφ : Function.Injective φ) (ψ : ∀ x, Y' (φ x) ≃ Y x)
    (f : α → Log Y' → ℝ) (c : OracleComp Y α) (l : Log Y) :
    expect f (c.mapQueries φ fun x => ψ x) (relabelLog φ ψ l) =
      expect (fun a l' => f a (relabelLog φ ψ l')) c l := by
  induction c generalizing l with
  | pure a => rfl
  | queryBind x k ih =>
    simp only [mapQueries]
    cases h : l.dlookup x with
    | some y =>
      have h' : (relabelLog φ ψ l).dlookup (φ x) = some ((ψ x).symm y) := by
        rw [dlookup_relabelLog hφ ψ x l, h, Option.map_some]
      rw [expect_queryBind_of_lookup h', expect_queryBind_of_lookup h, Equiv.apply_symm_apply]
      exact ih y l
    | none =>
      have h' : (relabelLog φ ψ l).dlookup (φ x) = none := by
        rw [dlookup_relabelLog hφ ψ x l, h, Option.map_none]
      rw [expect_queryBind_of_fresh h', expect_queryBind_of_fresh h,
        Fintype.card_congr (ψ x)]
      congr 1
      simp only [relabelLog_append, ih]
      exact Equiv.sum_comp (ψ x) fun y => expect (fun a l' => f a (relabelLog φ ψ l'))
        (k y) (l ++ [⟨x, y⟩])

/-- **Relabelling preserves probabilities.** -/
theorem prob_mapQueries {φ : X → X'} (hφ : Function.Injective φ) (ψ : ∀ x, Y' (φ x) ≃ Y x)
    (E : α → Log Y' → Prop) (c : OracleComp Y α) (l : Log Y) :
    prob E (c.mapQueries φ fun x => ψ x) (relabelLog φ ψ l) =
      prob (fun a l' => E a (relabelLog φ ψ l')) c l := by
  unfold prob
  exact expect_mapQueries hφ ψ _ c l

end OracleComp

end Cryptix.CertiFRI.Oracle
