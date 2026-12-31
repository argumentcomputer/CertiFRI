import CryptixProofs.CertiAkita.LinkDatabase
import CryptixProofs.CertiAkita.DatabaseProgress

/-!
# Fresh-entry bound for tests depending on a tagged history

Without an outgoing link collision there is at most one earlier history
for the new key. A new entry could also complete the missing history of
an old key. Accounting for this possibility costs one additional link
match per occupied key, even if the database was queried out of order.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

variable {q : ℕ} (p : Params q) (tries : ℕ)
  (test : List (Key p tries × Word) → Key p tries → Word → Prop)

/-- Either two distinct keys have equal outgoing links, or a recorded
reply passes the test determined by its complete linked history. -/
def badLink (D : DB p tries) : Prop :=
  (∃ x z w v, x ≠ z ∧ D x = some w ∧ D z = some v ∧ w.1 = v.1) ∨
  ∃ pre x w, History p tries D x pre ∧ D x = some w ∧ test pre x w

variable {p tries}

private theorem half_rate (a : Half) :
    FractionLE (fun w : Word => w.1 = a) (1 / 2^256) := by
  have rate : FractionLE (fun x : Half => x = a) (1 / 2^256) := by
    simpa only [Half, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using FractionLE.eq a
  obtain ⟨s, size, mem⟩ := rate
  refine ⟨s ×ˢ Finset.univ, ?_, fun w hw =>
    Finset.mem_product.mpr ⟨mem w.1 hw, Finset.mem_univ _⟩⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right size (Nat.cast_nonneg _)

private def linkHit (D : DB p tries) (w : Word) : Prop :=
  ∃ t a, D t = some a ∧ (w.1 = t.2.1 ∨ w.1 = a.1)

private theorem link_rate (D : DB p tries) {N : ℕ} (size : dbSize D < N) :
    FractionLE (linkHit D) (2 * (N : ℝ) / 2^256) := by
  let keys := (Finset.univ.filter fun t => (D t).isSome).toList
  have len : keys.length = dbSize D := Finset.length_toList _
  have each (t : Key p tries) (_ : t ∈ keys) :
      FractionLE (fun w : Word => ∃ a, D t = some a ∧ (w.1 = t.2.1 ∨ w.1 = a.1))
        (1 / 2^256 + 1 / 2^256) := by
    refine ((half_rate t.2.1).or (half_rate ((D t).getD (0,0)).1)).mono_left ?_
    rintro w ⟨a, ha, hit⟩
    rwa [ha, Option.getD_some]
  refine ((FractionLE.exists_mem_list keys each).mono_left ?_).mono_right ?_
  · rintro w ⟨t, a, ha, hit⟩
    exact ⟨t, Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [ha]⟩), a, ha, hit⟩
  · rw [len, ← add_div, one_add_one_eq_two, mul_div_assoc', mul_comm]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size.le) (by norm_num)) (by positivity)

private theorem test_rate {ε : ℝ} (rate : ∀ pre x, FractionLE (test pre x) ε)
    (hε : 0 ≤ ε) (D : DB p tries) (x : Key p tries) (old : ¬ badLink p tries test D) :
    FractionLE (fun w => ∃ pre, History p tries D x pre ∧ test pre x w) ε := by
  by_cases exists_pre : ∃ pre, History p tries D x pre
  · obtain ⟨pre, h⟩ := exists_pre
    refine (rate pre x).mono_left ?_
    rintro w ⟨prev, h', hit⟩
    have unique : ∀ a b u v, D a = some u → D b = some v → u.1 = v.1 → a = b := by
      intro a b u v ha hb link
      by_contra ne
      exact old (.inl ⟨a, b, u, v, ne, ha, hb, link⟩)
    rwa [history_unique unique h h']
  · refine (FractionLE.false.mono_right hε).mono_left ?_
    rintro w ⟨pre, h, _⟩
    exact exists_pre ⟨pre, h⟩

private theorem first_hit (D : DB p tries) (x : Key p tries) (w : Word)
    (old : ¬ badLink p tries test D)
    (new : badLink p tries test (Function.update D x (some w))) :
    (∃ pre, History p tries D x pre ∧ test pre x w) ∨ linkHit D w := by
  rcases new with ⟨s, t, a, b, ne, ha, hb, link⟩ | ⟨pre, z, v, h, entry, hit⟩
  · by_cases hs : s = x
    · subst s
      rw [Function.update_self, Option.some.injEq] at ha
      rw [Function.update_of_ne ne.symm] at hb
      subst a
      exact .inr ⟨t, b, hb, .inr link⟩
    rw [Function.update_of_ne hs] at ha
    by_cases ht : t = x
    · subst t
      rw [Function.update_self, Option.some.injEq] at hb
      subst b
      exact .inr ⟨s, a, ha, .inr link.symm⟩
    rw [Function.update_of_ne ht] at hb
    exact (old (.inl ⟨s, t, a, b, ne, ha, hb, link⟩)).elim
  · by_cases hz : z = x
    · subst z
      rw [Function.update_self, Option.some.injEq] at entry
      subst v
      exact .inl ⟨pre, history_remove_self h, hit⟩
    rw [Function.update_of_ne hz] at entry
    right
    by_contra no_link
    have fresh : ∀ t a, D t = some a → w.1 ≠ t.2.1 := by
      intro t a ha eq
      exact no_link ⟨t, a, ha, .inl eq⟩
    exact old (.inr ⟨pre, z, v, history_remove_other entry fresh h, entry, hit⟩)

variable (p tries)

/-- Each query pays the rate for a single fixed prefix plus at most
two possible link matches per prior entry. -/
theorem link_progress {ε : ℝ} (rate : ∀ pre x, FractionLE (test pre x) ε) (hε : 0 ≤ ε)
    (N : ℕ) : Qrom.Progress (badLink p tries test) N (ε + 2 * (N : ℝ) / 2^256) where
  nonneg := by positivity
  empty := by simp [badLink, emptyDB]
  mono := by
    rintro D D' ext (⟨x, z, w, v, ne, hx, hz, link⟩ | ⟨pre, x, w, h, hx, hit⟩)
    · exact .inl ⟨x, z, w, v, ne, ext _ _ hx, ext _ _ hz, link⟩
    · exact .inr ⟨pre, x, w, history_mono ext h, ext _ _ hx, hit⟩
  step := by
    intro D x size _ old
    refine ((test_rate test rate hε D x old).or (link_rate D size)).mono_left ?_
    exact fun w h => first_hit test D x w old h

end Cryptix.CertiAkita.OracleReplay.Tagged
