import CryptixProofs.CertiAkita.WeightedRecorderLinkStable

/-!
# Compressed-oracle progress for weighted WHIR keys

The test of each recorded answer can depend on the evolving database.
The extra five references in a weighted key enlarge the touched set
to nine digests per stored entry. Account for both entering and leaving
the marked database event.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR.Qrom
open scoped Classical

abbrev Test := Table → WhirQromX → WhirQromY → Prop

def Trouble (test : Test) (D : Table) :=
  DbHasCollision whirObs D ∨ ∃ x y, D x = some y ∧ test D x y

def avoid (x : WhirQromX) := links x ∪ keyRefDigests x

def Stable (test : Test) :=
  ∀ (D : Table) (x : WhirQromX) (u : WhirQromY), ¬DbHasCollision whirObs D →
    D x = none → u 0 ∉ touched D → ∀ (k : WhirQromX) (y : WhirQromY),
      u 0 ∉ avoid k → (test (Function.update D x (some u)) k y ↔ test D k y)

theorem stable_setup (scope : Scope) : Stable (mark scope) := by
  intro D x u nc absent fresh k y safe
  exact mark_stable scope nc absent fresh k y (fun h => safe (Finset.mem_union_left _ h))

private theorem stored {D : Table} {k : WhirQromX} {y : WhirQromY} {d : Digest64}
    (fresh : d ∉ touched D) (h : D k = some y) : d ∉ avoid k := by
  have yes : (D k).isSome := by rw [h]; rfl
  intro mem
  cases Finset.mem_union.mp mem with
  | inl l => exact fresh_link fresh yes l
  | inr r => exact fresh_old fresh (mem_dbTouched_of_mentioned (mem_dbMentionedDigests yes r))

def referenceCost (k : ℕ) := (9:ℝ) * ((k+1 : ℕ) : ℝ) / Fintype.card Digest64

private theorem reference_rate {k : ℕ} {D : Table} (sz : dbSize D ≤ k) (x : WhirQromX) :
    FractionLE (fun u : WhirQromY => u 0 ∈ touched D ∪ avoid x) (referenceCost k) := by
  have cap : (touched D ∪ avoid x).card ≤ 9 * (k+1) := by
    have hx : (avoid x).card ≤ 5 + 3 :=
      (Finset.card_union_le ..).trans (Nat.add_le_add (links_card x) (keyRefDigests_card_le x))
    refine (Finset.card_union_le ..).trans ?_
    have := touched_card D
    omega
  apply (whirObs_mem_finset_fractionLE _).mono_right
  exact div_le_div_of_nonneg_right (by exact_mod_cast cap) (Nat.cast_nonneg _)

private theorem enter {test : Test} (stable : Stable test) {ε : ℝ}
    (rate : ∀ D x, FractionLE (test D x) ε)
    (k : ℕ) (D : Table) (x : WhirQromX) (sz : dbSize D ≤ k) (absent : D x = none)
    (ok : ¬ Trouble test D) :
    FractionLE (fun u => Trouble test (Function.update D x (some u))) (ε + referenceCost k) := by
  refine ((rate D x).or (reference_rate sz x)).mono_left ?_
  intro u bad
  by_cases clash : u 0 ∈ touched D ∪ avoid x
  · exact Or.inr clash
  have fresh : u 0 ∉ touched D := fun h => clash (Finset.mem_union_left _ h)
  have nc : ¬ DbHasCollision whirObs D := fun h => ok (.inl h)
  have same := stable D x u nc absent fresh
  rcases bad with col | ⟨z,y,key,bad⟩
  · exact False.elim (noCol_update_of_not_output nc absent
      (fun h => fresh_old fresh (mem_dbTouched_of_output h)) col)
  · by_cases current : z = x
    · subst z
      rw [Function.update_self] at key
      cases key
      exact Or.inl ((same x u (fun h => clash (Finset.mem_union_right _ h))).mp bad)
    rw [Function.update_of_ne current] at key
    exact False.elim (ok (.inr ⟨z,y,key,(same z y (stored fresh key)).mp bad⟩))

private theorem leave {test : Test} (stable : Stable test)
    (k : ℕ) (D : Table) (x : WhirQromX) (sz : dbSize D ≤ k) (absent : D x = none)
    (bad : Trouble test D) :
    FractionLE (fun u => ¬Trouble test (Function.update D x (some u))) (referenceCost k) := by
  refine (reference_rate sz x).mono_left ?_
  intro u ok
  by_cases col : DbHasCollision whirObs D
  · obtain ⟨a,b,ne,p,q,d,ka,kb,ha,hb⟩ := col
    have diff {i v} (h : D i = some v) : i ≠ x := fun e => by rw [e,absent] at h; cases h
    exact False.elim (ok (.inl ⟨a,b,ne,p,q,d,by rwa [Function.update_of_ne (diff ka)],
      by rwa [Function.update_of_ne (diff kb)],ha,hb⟩))
  obtain ⟨z,y,key,hit⟩ := bad.resolve_left col
  have diff : z ≠ x := fun e => by rw [e,absent] at key; cases key
  by_contra clash
  have fresh : u 0 ∉ touched D := fun h => clash (Finset.mem_union_left _ h)
  exact ok (.inr ⟨z,y,by rwa [Function.update_of_ne diff],
    (stable D x u col absent fresh z y (stored fresh key)).mpr hit⟩)

/-- A reusable bound for a pointwise-rated, insertion-stable WHIR test.
The coefficient 180 covers 20 times the nine-reference overhead. -/
theorem progress {test : Test} (stable : Stable test) {ε : ℝ} (nn : 0 ≤ ε)
    (rate : ∀ D x, FractionLE (test D x) ε)
    {W : Type*} [Fintype W] {V : WhirQromX → WhirQromY → QState W → QState W}
    (hV : ∀ x y, IsUnitary (V x y))
    (alg : QQueryAlgorithm (WhirQromX × W) WhirQromX WhirQromY)
    (hO : ∀ k, alg.oracleU k = compressedOracle V) (N : ℕ) :
    measProb (fun s => Trouble test s.2) (runAlg alg N) ≤
      (65/64 : ℝ) * 8 * (N : ℝ)^2 * ε + 65 * 180 * (N : ℝ)^3 / Fintype.card Digest64 := by
  have init : ¬ Trouble test emptyDB := by
    rintro (⟨_,_,_,_,_,_,h,_⟩ | ⟨_,_,h,_⟩) <;> cases h
  have pos (k : ℕ) : 0 ≤ referenceCost k := by unfold referenceCost; positivity
  have scaled (k : ℕ) :
      (180 : ℝ) * ((k+1 : ℕ) : ℝ) / Fintype.card Digest64 = 20 * referenceCost k := by
    unfold referenceCost
    ring
  refine compressed_oracle_combined_bound_young (D_dig := Digest64) hV alg hO _ init
    (C1h := 8) (C2h := 180) (by norm_num) (by norm_num) nn
    (fun k => ε + referenceCost k) referenceCost (fun k => add_nonneg nn (pos k)) pos
    (enter stable rate) (leave stable) ?_ ?_ N
  · intro k
    rw [scaled]
    linarith [pos k]
  · intro k
    rw [scaled]
    linarith

end Cryptix.CertiAkita.BlindedHop.Weighted
