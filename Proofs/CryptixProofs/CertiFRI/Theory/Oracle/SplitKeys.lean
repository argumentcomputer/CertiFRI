import CryptixProofs.CertiFRI.Theory.Oracle.Split

/-!
# Every query of a merged run has a coordinate in the coordinate log

`Outcome.of_merge` (`Theory/Oracle/Split.lean`) reads every coordinate answer of the final
coordinate log off the final log of the original oracle (`CoordsOf`). The converse direction on
keys holds as well: `merge e` asks the original oracle `x` only to answer some coordinate query
`⟨x, i⟩`, so every query of the final original log has a coordinate in the final coordinate log
(`KeysIn`). `Outcome.of_merge_keys` carries both properties through a run.
-/

namespace Cryptix.CertiFRI.Oracle

namespace OracleComp

variable {α : Type} {X' : Type} {Y' : X' → Type} {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}
  [DecidableEq X']

/-- Every query of `L` has some coordinate in the coordinate log `l`. -/
def KeysIn (L : Log Y') (l : Log (SplitAns B)) : Prop :=
  ∀ x, L.dlookup x ≠ none → ∃ i, l.dlookup ⟨x, i⟩ ≠ none

theorem keysIn_nil : KeysIn ([] : Log Y') ([] : Log (SplitAns B)) :=
  fun _ h => absurd (List.dlookup_nil _) h

theorem dlookup_append_ne_none {Z : Type} {W : Z → Type} [DecidableEq Z] {l : Log W} {z : Z}
    (m : Log W) (h : l.dlookup z ≠ none) : (l ++ m).dlookup z ≠ none := by
  rw [List.dlookup_append]
  cases hz : l.dlookup z with
  | none => exact absurd hz h
  | some w => simp

/-- A key of `L` keeps its coordinate when the coordinate log grows. -/
theorem KeysIn.append_right {L : Log Y'} {l : Log (SplitAns B)} (h : KeysIn L l)
    (m : Log (SplitAns B)) : KeysIn L (l ++ m) := fun x hx => by
  obtain ⟨i, hi⟩ := h x hx
  exact ⟨i, dlookup_append_ne_none m hi⟩

/-- **Every outcome of `merge e c` is an outcome of `c`**, with the coordinate answers of the
final coordinate log read off the final log of the original oracle, and every query of that log
with a coordinate in the final coordinate log. -/
theorem Outcome.of_merge_keys (e : ∀ x, Y' x ≃ ∀ i, B x i) :
    ∀ (c : OracleComp (SplitAns B) α) (L : Log Y') (l : Log (SplitAns B)) (a : α) (L' : Log Y'),
      CoordsOf e L l → KeysIn L l → Outcome (merge e c) L a L' →
        ∃ l', Outcome c l a l' ∧ CoordsOf e L' l' ∧ KeysIn L' l'
  | .pure a₀, L, l, a, L', hc, hk, h => by
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h
    exact ⟨l, ⟨rfl, rfl⟩, hc, hk⟩
  | .queryBind ⟨x, i⟩ k, L, l, a, L', hc, hk, h => by
    change Outcome (.queryBind x fun y => merge e (k (e x y i))) L a L' at h
    cases hx : L.dlookup x with
    | some y =>
      rw [outcome_queryBind_of_lookup hx] at h
      cases hl : l.dlookup ⟨x, i⟩ with
      | some v =>
        obtain ⟨y', hy', rfl⟩ := hc x i v hl
        rw [hx] at hy'
        cases hy'
        obtain ⟨l', h₁, h₂, h₃⟩ := Outcome.of_merge_keys e _ L l a L' hc hk h
        exact ⟨l', (outcome_queryBind_of_lookup hl k a l').mpr h₁, h₂, h₃⟩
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
        obtain ⟨l', h₁, h₂, h₃⟩ :=
          Outcome.of_merge_keys e _ L _ a L' hc' (hk.append_right _) h
        exact ⟨l', (outcome_queryBind_of_fresh hl k a l').mpr ⟨_, h₁⟩, h₂, h₃⟩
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
      have hk' : KeysIn (L ++ [⟨x, y⟩]) (l ++ [⟨⟨x, i⟩, e x y i⟩]) := by
        intro x' hx'
        by_cases hxx : x' = x
        · subst hxx
          refine ⟨i, ?_⟩
          rw [dlookup_append_single _ hl]
          exact Option.some_ne_none _
        · rw [dlookup_append_single_ne _ hxx] at hx'
          exact hk.append_right _ x' hx'
      obtain ⟨l', h₁, h₂, h₃⟩ := Outcome.of_merge_keys e _ _ _ a L' hc' hk' hy
      exact ⟨l', (outcome_queryBind_of_fresh hl k a l').mpr ⟨_, h₁⟩, h₂, h₃⟩

end OracleComp

end Cryptix.CertiFRI.Oracle
