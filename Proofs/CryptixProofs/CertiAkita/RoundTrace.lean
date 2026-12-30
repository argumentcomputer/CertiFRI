import CryptixProofs.CertiAkita.RoundRoots

/-!
# Locating the first agreeing sum-check update

Run two executions of the same verifier on common challenges. A trace
stores each pair of messages, the two incoming targets and the challenge
applied to that pair. The range trace also records the equality weight.

If the incoming targets differ and both executions accept against the
same terminal values, some update makes them equal. The proofs identify
the first such update in execution order. They do not require the modulus
to be prime or assume any distribution on the challenges.
-/

namespace Cryptix.CertiAkita.Sumcheck

/-- Values fixed before the scalar for this round is drawn. -/
inductive RoundPair (q : ℕ) where
  | range (a b : RangeMsg q) (tau s t : Fin q)
  | fused (a b : FusedMsg q) (s t : Fin q)

variable {q : ℕ} [NeZero q]

/-- A disagreement on the incoming target vanishes on the next update. -/
def RoundPair.hit : RoundPair q → Fin q → Prop
  | .range a b tau s t, r => s ≠ t ∧ a.next tau r s = b.next tau r t
  | .fused a b s t, r => s ≠ t ∧ a.next r s = b.next r t

/-- Replay both range checks, carrying forward the actual verifier updates. -/
def rangeTrace : List (Fin q) → List (Fin q) → List (RangeMsg q) → List (RangeMsg q) →
    Fin q → Fin q → List (RoundPair q × Fin q)
  | u :: tau, r :: rs, a :: left, b :: right, s, t =>
    (.range a b u s t, r) :: rangeTrace tau rs left right (a.next u r s) (b.next u r t)
  | _, _, _, _, _, _ => []

/-- Replay both fused checks in the order of the challenge list. -/
def fusedTrace : List (Fin q) → List (FusedMsg q) → List (FusedMsg q) →
    Fin q → Fin q → List (RoundPair q × Fin q)
  | r :: rs, a :: left, b :: right, s, t =>
    (.fused a b s t, r) :: fusedTrace rs left right (a.next r s) (b.next r t)
  | _, _, _, _, _ => []

/-- Split a trace at its first update that resolves distinct incoming targets. -/
def FirstHit (trace : List (RoundPair q × Fin q)) : Prop :=
  ∃ pre p post, trace = pre ++ p :: post ∧ (∀ e ∈ pre, ¬e.1.hit e.2) ∧ p.1.hit p.2

namespace FirstHit

variable {trace : List (RoundPair q × Fin q)} {p : RoundPair q × Fin q}

private theorem here (h : p.1.hit p.2) : FirstHit (p :: trace) :=
  ⟨[], p, trace, rfl, by simp, h⟩

private theorem later (h : ¬p.1.hit p.2) (tail : FirstHit trace) : FirstHit (p :: trace) := by
  obtain ⟨pre, x, post, rfl, before, hit⟩ := tail
  refine ⟨p :: pre, x, post, rfl, ?_, hit⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact before e he

theorem mem (h : FirstHit trace) : ∃ e ∈ trace, e.1.hit e.2 := by
  obtain ⟨pre, x, post, rfl, _, hit⟩ := h
  exact ⟨x, List.mem_append_right _ List.mem_cons_self, hit⟩

end FirstHit

theorem checkRange_firstHit (tau rs : List (Fin q)) (left right : List (RangeMsg q))
    (s t claimed : Fin q) (hne : s ≠ t)
    (hl : checkRange tau rs left s claimed = true)
    (hr : checkRange tau rs right t claimed = true) :
    FirstHit (rangeTrace tau rs left right s t) := by
  induction rs generalizing tau left right s t with
  | nil =>
    cases tau <;> cases left <;> cases right <;> simp [checkRange] at hl hr
    exact (hne (hl.trans hr.symm)).elim
  | cons r rs ih =>
    cases tau with
    | nil => simp [checkRange] at hl
    | cons u tau =>
      cases left with
      | nil => simp [checkRange] at hl
      | cons a left =>
        cases right with
        | nil => simp [checkRange] at hr
        | cons b right =>
          rw [rangeTrace]
          by_cases he : a.next u r s = b.next u r t
          · exact FirstHit.here ⟨hne, he⟩
          · exact FirstHit.later (fun h => he h.2) (ih _ _ _ _ _ he hl hr)

theorem checkFused_firstHit (rs : List (Fin q)) (left right : List (FusedMsg q))
    (s t w m a : Fin q) (hne : s ≠ t)
    (hl : checkFused rs left s w m a = true)
    (hr : checkFused rs right t w m a = true) :
    FirstHit (fusedTrace rs left right s t) := by
  induction rs generalizing left right s t with
  | nil =>
    cases left <;> cases right <;> simp [checkFused] at hl hr
    exact (hne (hl.trans hr.symm)).elim
  | cons r rs ih =>
    cases left with
    | nil => simp [checkFused] at hl
    | cons b left =>
      cases right with
      | nil => simp [checkFused] at hr
      | cons c right =>
        rw [fusedTrace]
        by_cases he : b.next r s = c.next r t
        · exact FirstHit.here ⟨hne, he⟩
        · exact FirstHit.later (fun h => he h.2) (ih _ _ _ _ he hl hr)

theorem checkRange_hit (tau rs : List (Fin q)) (left right : List (RangeMsg q))
    (s t claimed : Fin q) (hne : s ≠ t)
    (hl : checkRange tau rs left s claimed = true)
    (hr : checkRange tau rs right t claimed = true) :
    ∃ p ∈ rangeTrace tau rs left right s t, p.1.hit p.2 :=
  (checkRange_firstHit tau rs left right s t claimed hne hl hr).mem

theorem checkFused_hit (rs : List (Fin q)) (left right : List (FusedMsg q))
    (s t w m a : Fin q) (hne : s ≠ t)
    (hl : checkFused rs left s w m a = true)
    (hr : checkFused rs right t w m a = true) :
    ∃ p ∈ fusedTrace rs left right s t, p.1.hit p.2 :=
  (checkFused_firstHit rs left right s t w m a hne hl hr).mem

end Cryptix.CertiAkita.Sumcheck
