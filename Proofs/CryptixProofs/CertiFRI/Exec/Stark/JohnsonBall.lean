import CryptixProofs.CertiFRI.Exec.Stark.Shard
import CryptixProofs.CertiFRI.Theory.ProximityGap.Johnson

/-!
# Per-circuit Johnson balls for the DEEP-ALI STARK (Lemmas B & C)

Beyond the unique-decoding radius a committed column no longer determines one
polynomial. This file replaces the single decoded polynomial of `Exec/Stark/Columns.lean`
(`StarkModel.colPoly`, which needs `StrictMargin`) by the **list** of all low-degree tuples
that agree *jointly* with the committed columns of one active circuit on a common dense set.

## Contents

* `circWord`: the committed words of the columns of one active circuit, laid out as
  `pre ++ main ++ stage2 ++ quotient`. `colsOfTuple`: the zero-padded `Columns` read off a tuple
  of polynomials in that layout.
* `InBall`: a tuple of polynomials of degree at most `2 ^ k` agreeing with the committed
  words of the circuit on a common set `B ⊆ M.coset (k + lb)` with `θ * |coset| ≤ |B|`.
* `exists_ballFinset` (**Lemma B**): in the Johnson regime `ρ < θ ^ 2` (`ρ = 2 ^ (-lb)`), the
  ball lies in a finset of at most `L` tuples whenever `(θ - ρ) / (θ ^ 2 - ρ) < L + 1`, by the
  width-independent interleaved Johnson bound `card_correlatedTuples_le_johnson`.
* `CircCFail`, `CircAFail`, `CircZFail`: the constraint, folded-constraint and out-of-domain
  failures of one circuit for arbitrary columns.
* `ConstraintFailJ`, `AlphaFailJ`, `ZetaFailJ` (**Lemma C**): *some* active circuit fails for
  *every* tuple of its Johnson ball. `ConstraintFailJW`, `AlphaFailJW`, `ZetaFailJW`: the same for
  the tuples that satisfy a condition `ok` fixed beforehand (for example their values at a pinning
  point); the unrestricted events are the case `ok = True`.
* `fractionLE_alphaFailJW`, `fractionLE_zetaFailJW`, and their instances `fractionLE_alphaFailJ`,
  `fractionLE_zetaFailJ`: the constraint and out-of-domain challenges
  cost a factor `L` (the Johnson list size) over the unique-decoding bounds, **independently of
  the number of circuits, of their heights, and of the number of shards**.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

/-! ## Johnson list-size helpers -/

section JohnsonHelpers

/-- Variant of `johnsonListBound_le_rel` that only asks `d - 1 ≤ ρ * n` (so a degree bound
`d = 2 ^ k + 1`, i.e. degree at most `2 ^ k`, fits rate `ρ = 2 ^ k / n` with no slack). -/
theorem johnsonListBound_le_rel' {n d A : ℕ} {ρ θ : ℝ}
    (hn : 0 < n) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hk_le_ρn : ((d - 1 : ℕ) : ℝ) ≤ ρ * n) (hgap : ρ < θ ^ 2) (hA : θ * n ≤ A) :
    (johnsonListBound n d A : ℝ) ≤ (θ - ρ) / (θ ^ 2 - ρ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR
  have hden_pos : 0 < θ ^ 2 - ρ := sub_pos.mpr hgap
  have hk0 : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hρ0 : 0 ≤ ρ := by
    by_contra hneg
    push Not at hneg
    have : ρ * n < 0 := mul_neg_of_neg_of_pos hneg hnR
    linarith
  have hρ_lt_θ : ρ < θ := by nlinarith
  have hk_le_θn : ((d - 1 : ℕ) : ℝ) ≤ θ * n := by nlinarith
  have hk_le_A : ((d - 1 : ℕ) : ℝ) ≤ (A : ℝ) := hk_le_θn.trans hA
  have hk_le_n : ((d - 1 : ℕ) : ℝ) ≤ n := by nlinarith
  have hρ_lt_θsq : ρ * (n : ℝ) ^ 2 < θ ^ 2 * (n : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right hgap hnsq
  have hJA : (n : ℝ) * ((d - 1 : ℕ) : ℝ) < (A : ℝ) ^ 2 := by
    have h1 : (n : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ ρ * (n : ℝ) ^ 2 := by nlinarith
    have h3 : θ ^ 2 * (n : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by nlinarith
    linarith
  have hJN : n * (d - 1) < A ^ 2 := by exact_mod_cast hJA
  have hdiv_le : (johnsonListBound n d A : ℝ) ≤
      (n : ℝ) * ((A : ℝ) - ((d - 1 : ℕ) : ℝ)) /
        ((A : ℝ) ^ 2 - (n : ℝ) * ((d - 1 : ℕ) : ℝ)) := by
    rw [johnsonListBound]
    have hsubpos : (0 : ℝ) < (A : ℝ) ^ 2 - (n : ℝ) * ((d - 1 : ℕ) : ℝ) := sub_pos.mpr hJA
    rw [le_div_iff₀ hsubpos]
    have hmul : (n * (A - (d - 1))) / (A ^ 2 - n * (d - 1)) * (A ^ 2 - n * (d - 1)) ≤
        n * (A - (d - 1)) := Nat.div_mul_le_self _ _
    have hmulR : (((n * (A - (d - 1))) / (A ^ 2 - n * (d - 1)) : ℕ) : ℝ) *
        (((A ^ 2 - n * (d - 1) : ℕ) : ℝ)) ≤ ((n * (A - (d - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    have hdA : d - 1 ≤ A := by exact_mod_cast hk_le_A
    rw [Nat.cast_sub (Nat.le_of_lt hJN), Nat.cast_pow, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub hdA] at hmulR
    exact hmulR
  refine hdiv_le.trans ?_
  have hdenA : 0 < (A : ℝ) ^ 2 - (n : ℝ) * ((d - 1 : ℕ) : ℝ) := sub_pos.mpr hJA
  have hdenθ : 0 < (θ * n) ^ 2 - (n : ℝ) * ((d - 1 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ ρ * (n : ℝ) ^ 2 := by nlinarith
    have h2 : (θ * n) ^ 2 = θ ^ 2 * (n : ℝ) ^ 2 := mul_pow θ (n : ℝ) 2
    linarith
  have hstep1 : (n : ℝ) * ((A : ℝ) - ((d - 1 : ℕ) : ℝ)) /
        ((A : ℝ) ^ 2 - (n : ℝ) * ((d - 1 : ℕ) : ℝ)) ≤
      (n : ℝ) * (θ * n - ((d - 1 : ℕ) : ℝ)) /
        ((θ * n) ^ 2 - (n : ℝ) * ((d - 1 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ hdenA hdenθ]
    have hdiff :
        (n : ℝ) * (θ * n - ((d - 1 : ℕ) : ℝ)) * ((A : ℝ) ^ 2 - (n : ℝ) * ((d - 1 : ℕ) : ℝ)) -
        (n : ℝ) * ((A : ℝ) - ((d - 1 : ℕ) : ℝ)) * ((θ * n) ^ 2 - (n : ℝ) * ((d - 1 : ℕ) : ℝ)) =
        (n : ℝ) * ((A : ℝ) - θ * n) *
          ((θ * n - ((d - 1 : ℕ) : ℝ)) * ((A : ℝ) - ((d - 1 : ℕ) : ℝ)) +
            ((d - 1 : ℕ) : ℝ) * ((n : ℝ) - ((d - 1 : ℕ) : ℝ))) := by ring
    have hnn : 0 ≤ (n : ℝ) * ((A : ℝ) - θ * n) *
        ((θ * n - ((d - 1 : ℕ) : ℝ)) * ((A : ℝ) - ((d - 1 : ℕ) : ℝ)) +
          ((d - 1 : ℕ) : ℝ) * ((n : ℝ) - ((d - 1 : ℕ) : ℝ))) := by
      have h0 : 0 ≤ (A : ℝ) - θ * n := sub_nonneg.mpr hA
      have h1 : 0 ≤ θ * n - ((d - 1 : ℕ) : ℝ) := sub_nonneg.mpr hk_le_θn
      have h2 : 0 ≤ (A : ℝ) - ((d - 1 : ℕ) : ℝ) := sub_nonneg.mpr hk_le_A
      have h3 : 0 ≤ (n : ℝ) - ((d - 1 : ℕ) : ℝ) := sub_nonneg.mpr hk_le_n
      positivity
    linarith
  refine hstep1.trans ?_
  rw [div_le_div_iff₀ hdenθ hden_pos]
  have hdiff2 :
      (θ - ρ) * ((θ * n) ^ 2 - (n : ℝ) * ((d - 1 : ℕ) : ℝ)) -
      (n : ℝ) * (θ * n - ((d - 1 : ℕ) : ℝ)) * (θ ^ 2 - ρ) =
      (n : ℝ) * θ * (1 - θ) * (ρ * n - ((d - 1 : ℕ) : ℝ)) := by ring
  have hnn2 : 0 ≤ (n : ℝ) * θ * (1 - θ) * (ρ * n - ((d - 1 : ℕ) : ℝ)) := by
    have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have h2 : 0 ≤ ρ * n - ((d - 1 : ℕ) : ℝ) := sub_nonneg.mpr hk_le_ρn
    positivity
  linarith

/-- A finset of size at most `L` turns per-element fraction bounds into a bound `L * ε` on the
fraction of challenges that are bad for some element. -/
theorem fractionLE_exists_mem_finset {ι β : Type*} [Fintype β] {p : ι → β → Prop}
    {S : Finset ι} {L : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hS : S.card ≤ L)
    (h : ∀ i ∈ S, FractionLE (p i) ε) :
    FractionLE (fun b => ∃ i ∈ S, p i b) (L * ε) := by
  have hl := FractionLE.exists_mem_list S.toList fun i hi => h i (Finset.mem_toList.mp hi)
  refine (hl.mono_left fun b ⟨i, hi, hb⟩ => ⟨i, Finset.mem_toList.mpr hi, hb⟩).mono_right ?_
  rw [Finset.length_toList]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hε

end JohnsonHelpers

/-! ## Decoding on a fixed agreement set (Lemma A) -/

section DecodeOnSet

variable {K : Type} [Field K]

open Classical in
/-- **The polynomial a word decodes to on a fixed set `B`**: a polynomial of degree at most `d`
agreeing with `f` on all of `B`, if there is one, and zero otherwise. -/
noncomputable def decodeOnSet (B : Finset K) (d : ℕ) (f : K → K) : K[X] :=
  if h : ∃ P : K[X], P.degree < (d + 1 : ℕ) ∧ ∀ x ∈ B, f x = P.eval x
  then Classical.choose h else 0

/-- **Lemma A (coherence without `StrictMargin`).** As soon as `B` has more than `d` points, the
polynomial a word decodes to on `B` is *any* polynomial of degree at most `d` agreeing with it on
`B`. Two claims on the same column at two opening points off `B` are therefore explained by the
same polynomial, with no unique-decoding margin. -/
theorem decodeOnSet_eq {B : Finset K} {d : ℕ} {f : K → K} {P : K[X]} (hB : d + 1 ≤ B.card)
    (hP : P.degree < (d + 1 : ℕ)) (hf : ∀ x ∈ B, f x = P.eval x) : decodeOnSet B d f = P := by
  have h : ∃ P : K[X], P.degree < (d + 1 : ℕ) ∧ ∀ x ∈ B, f x = P.eval x := ⟨P, hP, hf⟩
  obtain ⟨hQ, hfQ⟩ := Classical.choose_spec h
  rw [decodeOnSet, dite_eq_left h]
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq B ?_ fun x hx => ?_
  · calc (Classical.choose h - P).degree ≤ max (Classical.choose h).degree P.degree :=
          degree_sub_le _ _
      _ < (d + 1 : ℕ) := max_lt hQ hP
      _ ≤ B.card := by exact_mod_cast hB
  · rw [← hfQ x hx, hf x hx]

/-- The polynomial a word decodes to on `B` has degree at most `d`. -/
theorem degree_decodeOnSet_lt (B : Finset K) (d : ℕ) (f : K → K) :
    (decodeOnSet B d f).degree < (d + 1 : ℕ) := by
  unfold decodeOnSet
  split
  · next h => exact (Classical.choose_spec h).1
  · rw [degree_zero]
    exact WithBot.bot_lt_coe _

end DecodeOnSet

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## Tuples of polynomials as the columns of one circuit -/

section Tuples

/-- Coordinate `i` of a tuple, zero outside. -/
noncomputable def tupleAt {m : ℕ} (v : Fin m → K[X]) (i : ℕ) : K[X] :=
  if h : i < m then v ⟨i, h⟩ else 0

/-- The number of `pre`, `main` and `stage2` columns of a circuit. -/
def w12 (c : Circuit F) : ℕ := c.preprocessedWidth + c.mainWidth + c.stage2Width

/-- **The zero-padded columns of circuit `c`** read off a tuple laid out as
`pre ++ main ++ stage2 ++ quotient` (with `qw` quotient coordinates). -/
noncomputable def colsOfTuple (c : Circuit F) (qw : ℕ) {m : ℕ} (v : Fin m → K[X]) : Columns K where
  pre j := if j < c.preprocessedWidth then tupleAt v j else 0
  main j := if j < c.mainWidth then tupleAt v (c.preprocessedWidth + j) else 0
  stage2 j := if j < c.stage2Width then tupleAt v (c.preprocessedWidth + c.mainWidth + j) else 0
  quotient j := if j < qw then tupleAt v (w12 c + j) else 0

/-- The first `w12 c` coordinates of a tuple. -/
def projTuple (c : Circuit F) {qw : ℕ} (w : Fin (w12 c + qw) → K[X]) : Fin (w12 c) → K[X] :=
  fun i => w (Fin.castLE (Nat.le_add_right _ _) i)

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
theorem tupleAt_projTuple (c : Circuit F) {qw : ℕ} (w : Fin (w12 c + qw) → K[X]) {i : ℕ}
    (hi : i < w12 c) : tupleAt (projTuple c w) i = tupleAt w i := by
  unfold tupleAt projTuple
  rw [dite_eq_left hi, dite_eq_left (show i < w12 c + qw by omega)]
  rfl

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
/-- Projecting a tuple keeps its `pre`, `main` and `stage2` columns. -/
theorem colsOfTuple_projTuple (c : Circuit F) (qw : ℕ) (w : Fin (w12 c + qw) → K[X]) :
    (colsOfTuple c qw (projTuple c w)).pre = (colsOfTuple c qw w).pre ∧
      (colsOfTuple c qw (projTuple c w)).main = (colsOfTuple c qw w).main ∧
      (colsOfTuple c qw (projTuple c w)).stage2 = (colsOfTuple c qw w).stage2 := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · simp only [colsOfTuple]
    split_ifs with hj
    · exact tupleAt_projTuple c w (by unfold w12; omega)
    · rfl
  · simp only [colsOfTuple]
    split_ifs with hj
    · exact tupleAt_projTuple c w (by unfold w12; omega)
    · rfl
  · simp only [colsOfTuple]
    split_ifs with hj
    · exact tupleAt_projTuple c w (by unfold w12; omega)
    · rfl

omit [DecidableEq K] in
private theorem natDegree_tupleAt_le {m : ℕ} {v : Fin m → K[X]} {e : ℕ}
    (hv : ∀ i, (v i).degree < (e + 1 : ℕ)) (i : ℕ) : (tupleAt v i).natDegree ≤ e := by
  unfold tupleAt
  split
  · next h => exact natDegree_le_iff_degree_le.mpr (Order.le_of_lt_succ (by exact_mod_cast hv _))
  · rw [natDegree_zero]; exact Nat.zero_le _

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
/-- The columns read off a tuple of polynomials of degree at most `e` have degree at most `e`. -/
theorem degLE_colsOfTuple (c : Circuit F) (qw : ℕ) {m : ℕ} {v : Fin m → K[X]} {e : ℕ}
    (hv : ∀ i, (v i).degree < (e + 1 : ℕ)) : (colsOfTuple c qw v).DegLE e := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;>
  · simp only [colsOfTuple]
    split
    · exact natDegree_tupleAt_le hv _
    · rw [natDegree_zero]; exact Nat.zero_le _

section ColsOfTupleAccess

variable (c : Circuit F) (qw : ℕ) {m : ℕ} (v : Fin m → K[X])

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
theorem colsOfTuple_pre {j : ℕ} (hj : j < c.preprocessedWidth) (hlt : j < m) :
    (colsOfTuple c qw v).pre j = v ⟨j, hlt⟩ := by
  simp only [colsOfTuple, hj, ↓reduceIte, tupleAt, dite_eq_left hlt]

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
theorem colsOfTuple_main {j : ℕ} (hj : j < c.mainWidth) (hlt : c.preprocessedWidth + j < m) :
    (colsOfTuple c qw v).main j = v ⟨c.preprocessedWidth + j, hlt⟩ := by
  simp only [colsOfTuple, hj, ↓reduceIte, tupleAt, dite_eq_left hlt]

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
theorem colsOfTuple_stage2 {j : ℕ} (hj : j < c.stage2Width)
    (hlt : c.preprocessedWidth + c.mainWidth + j < m) :
    (colsOfTuple c qw v).stage2 j = v ⟨c.preprocessedWidth + c.mainWidth + j, hlt⟩ := by
  simp only [colsOfTuple, hj, ↓reduceIte, tupleAt, dite_eq_left hlt]

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
theorem colsOfTuple_quotient {j : ℕ} (hj : j < qw) (hlt : w12 c + j < m) :
    (colsOfTuple c qw v).quotient j = v ⟨w12 c + j, hlt⟩ := by
  simp only [colsOfTuple, hj, ↓reduceIte, tupleAt, dite_eq_left hlt]

end ColsOfTupleAccess

end Tuples

/-! ## The committed words of one circuit and its Johnson ball -/

section Ball

variable (M : StarkModel F EF K) (sys : System F D)

/-- **The committed word of coordinate `i` of active circuit `p = (ci, pos)`**, in the layout
`pre ++ main ++ stage2 ++ quotient`, on the coset of its height `logDegrees[pos] + lb`. -/
noncomputable def circWord (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (p : ℕ × ℕ) (i : ℕ) : K → K :=
  if i < (sys.circuits.getD p.1 default).preprocessedWidth then
    match sys.preprocessedCommit with
    | some root => M.colWord com root
        (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 3 []))
        (fixedRank sys p.1) i (logDegrees.getD p.2 0 + sys.fri.logBlowup)
    | none => fun _ => 0
  else if i < (sys.circuits.getD p.1 default).preprocessedWidth +
      (sys.circuits.getD p.1 default).mainWidth then
    M.colWord com stage1
      (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 0 []))
      p.2 (i - (sys.circuits.getD p.1 default).preprocessedWidth)
      (logDegrees.getD p.2 0 + sys.fri.logBlowup)
  else if i < w12 (sys.circuits.getD p.1 default) then
    M.colWord com stage2
      (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 1 []))
      p.2 (i - (sys.circuits.getD p.1 default).preprocessedWidth -
        (sys.circuits.getD p.1 default).mainWidth)
      (logDegrees.getD p.2 0 + sys.fri.logBlowup)
  else
    M.colWord com quot
      (batchDims sys.fri.logBlowup ((starkShape sys M.extData.d active logDegrees).getD 2 []))
      p.2 (i - w12 (sys.circuits.getD p.1 default)) (logDegrees.getD p.2 0 + sys.fri.logBlowup)

/-- **The Johnson ball of active circuit `p`**: tuples of polynomials of degree at most
`2 ^ logDegrees[pos]` agreeing *jointly* with the committed words of the circuit on a common
set `B` of the coset holding a fraction `θ` of it. -/
def InBall (com : Compiled.Committed K D) (active : Array Bool) (logDegrees : Array ℕ)
    (stage1 stage2 quot : D) (θ : ℝ) (p : ℕ × ℕ) {m : ℕ} (v : Fin m → K[X]) : Prop :=
  (∀ i, (v i).degree < (2 ^ logDegrees.getD p.2 0 + 1 : ℕ)) ∧
    ∃ B ⊆ M.coset (logDegrees.getD p.2 0 + sys.fri.logBlowup),
      θ * (M.coset (logDegrees.getD p.2 0 + sys.fri.logBlowup)).card ≤ B.card ∧
      ∀ x ∈ B, ∀ i : Fin m,
        circWord M sys com active logDegrees stage1 stage2 quot p i x = (v i).eval x

variable {M sys}

/-- The projection of a tuple of the ball with quotient is in the ball without quotient. -/
theorem inBall_projTuple {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ} {p : ℕ × ℕ} {qw : ℕ}
    {w : Fin (w12 (sys.circuits.getD p.1 default) + qw) → K[X]}
    (h : InBall M sys com active logDegrees stage1 stage2 quot θ p w) :
    InBall M sys com active logDegrees stage1 stage2 quot θ p
      (projTuple (sys.circuits.getD p.1 default) w) := by
  obtain ⟨hdeg, B, hB, hcard, hagree⟩ := h
  exact ⟨fun i => hdeg _, B, hB, hcard, fun x hx i =>
    hagree x hx (Fin.castLE (Nat.le_add_right _ _) i)⟩

/-- The ball without quotient does not read the commitment to the quotients. -/
theorem inBall_quot_congr {com com' : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot quot' : D} {θ : ℝ} {p : ℕ × ℕ}
    (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    {v : Fin (w12 (sys.circuits.getD p.1 default)) → K[X]} :
    InBall M sys com active logDegrees stage1 stage2 quot θ p v ↔
      InBall M sys com' active logDegrees stage1 stage2 quot' θ p v := by
  have hw : ∀ i : Fin (w12 (sys.circuits.getD p.1 default)),
      circWord M sys com active logDegrees stage1 stage2 quot p i =
        circWord M sys com' active logDegrees stage1 stage2 quot' p i := by
    intro i
    have hi := i.isLt
    unfold circWord
    split_ifs with ha hb
    · cases hpc : sys.preprocessedCommit with
      | none => rfl
      | some root =>
        simp only
        unfold StarkModel.colWord
        rw [h3 root hpc]
    · unfold StarkModel.colWord; rw [h1]
    · unfold StarkModel.colWord; rw [h2]
  unfold InBall
  simp only [hw]

/-- **Lemma B, for any family of words.** In the Johnson regime `ρ < θ ^ 2` with
`ρ = 2 ^ (-lb)`, the tuples of polynomials of degree at most `2 ^ h` that agree jointly with the
words `u` on a set holding a fraction `θ` of the coset of `2 ^ (h + lb)` points lie in a finset of
at most `L` tuples whenever `(θ - ρ) / (θ ^ 2 - ρ) < L + 1`, independently of the number of
words. -/
theorem exists_wordBallFinset (M : StarkModel F EF K) (lb h : ℕ) {m : ℕ} (u : Fin m → K → K)
    {θ : ℝ} {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ lb < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ lb) / (θ ^ 2 - (1 / 2 : ℝ) ^ lb) < L + 1)
    (hh : h + lb ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ S : Finset (Fin m → K[X]), S.card ≤ L ∧
      ∀ v : Fin m → K[X], (∀ i, (v i).degree < (2 ^ h + 1 : ℕ)) →
        (∃ B ⊆ M.coset (h + lb), θ * (M.coset (h + lb)).card ≤ B.card ∧
          ∀ x ∈ B, ∀ i : Fin m, u i x = (v i).eval x) → v ∈ S := by
  set ρ : ℝ := (1 / 2 : ℝ) ^ lb
  set Dc := M.coset (h + lb)
  set Ball : (Fin m → K[X]) → Prop := fun v => (∀ i, (v i).degree < (2 ^ h + 1 : ℕ)) ∧
    ∃ B ⊆ Dc, θ * (Dc.card : ℝ) ≤ B.card ∧ ∀ x ∈ B, ∀ i : Fin m, u i x = (v i).eval x
  have hcard : Dc.card = 2 ^ (h + lb) := M.card_coset hh
  set A : ℕ := ⌈θ * (Dc.card : ℝ)⌉₊
  have hρn : ρ * (Dc.card : ℝ) = (2 : ℝ) ^ h := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_assoc, mul_comm ρ, mul_assoc]
    dsimp only [ρ]
    rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
  have hDpos : (0 : ℝ) < Dc.card := by rw [hcard]; positivity
  have hθA : θ * (Dc.card : ℝ) ≤ A := Nat.le_ceil _
  -- Any finite subfamily of the ball has at most `L` elements.
  have hsub : ∀ t : Finset (Fin m → K[X]), (∀ v ∈ t, Ball v) → t.card ≤ L := by
    intro t ht
    have hJ : Dc.card * ((2 ^ h + 1) - 1) < A ^ 2 := by
      have hA0 : (0 : ℝ) ≤ θ * Dc.card := by positivity
      have hlt : (Dc.card : ℝ) * ((2 : ℝ) ^ h) < (A : ℝ) ^ 2 := by
        have h1 : (Dc.card : ℝ) * (2 : ℝ) ^ h = ρ * (Dc.card : ℝ) ^ 2 := by
          rw [← hρn]; ring
        have h2 : ρ * (Dc.card : ℝ) ^ 2 < θ ^ 2 * (Dc.card : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right hgap (by positivity)
        have h3 : θ ^ 2 * (Dc.card : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hA0 hθA 2
        linarith
      rw [Nat.add_sub_cancel]
      exact_mod_cast hlt
    have hj := card_correlatedTuples_le_johnson (D := Dc) (d := 2 ^ h + 1) (A := A) (u := u) hJ
      (L := t) (fun v hv i => (ht v hv).1 i) (fun v hv => by
        obtain ⟨-, B, hBD, hB, hagree⟩ := ht v hv
        have hBsub : B ⊆ tupleAgreeSet Dc u v := fun x hx =>
          Finset.mem_filter.mpr ⟨hBD hx, fun i => hagree x hx i⟩
        exact (Nat.ceil_le.mpr hB).trans (Finset.card_le_card hBsub))
    have hrel := johnsonListBound_le_rel' (n := Dc.card) (d := 2 ^ h + 1) (A := A) (ρ := ρ)
      (θ := θ) (Finset.card_pos.mpr (Finset.card_pos.mp (by rw [hcard]; positivity))) hθ0 hθ1
      (by rw [Nat.add_sub_cancel, hρn]; push_cast; rfl) hgap hθA
    have hlt : (t.card : ℝ) < L + 1 := lt_of_le_of_lt ((Nat.cast_le.mpr hj).trans hrel) hL
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  -- Hence the ball is finite.
  have hfin : {v : Fin m → K[X] | Ball v}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (L + 1)
    have := hsub t fun v hv => ht hv
    omega
  exact ⟨hfin.toFinset, hsub _ fun v hv => (Set.Finite.mem_toFinset hfin).mp hv,
    fun v hdeg hB => (Set.Finite.mem_toFinset hfin).mpr ⟨hdeg, hB⟩⟩

/-- **Lemma B (per-circuit Johnson list).** In the Johnson regime `ρ < θ ^ 2` with `ρ = 2 ^ (-lb)`,
the Johnson ball of an active circuit whose coset exists in the field lies in a finset of at most
`L` tuples whenever `(θ - ρ) / (θ ^ 2 - ρ) < L + 1` — independently of the number of columns. -/
theorem exists_ballFinset (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) {θ : ℝ} (p : ℕ × ℕ) (m : ℕ) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hh : logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ S : Finset (Fin m → K[X]), S.card ≤ L ∧
      ∀ v : Fin m → K[X], InBall M sys com active logDegrees stage1 stage2 quot θ p v → v ∈ S := by
  obtain ⟨S, hS, hmem⟩ := exists_wordBallFinset M sys.fri.logBlowup (logDegrees.getD p.2 0)
    (fun i : Fin m => circWord M sys com active logDegrees stage1 stage2 quot p i) hθ0 hθ1 hgap hL
    hh
  exact ⟨S, hS, fun v hv => hmem v hv.1 hv.2⟩

end Ball

/-! ## Circuit-level failures for arbitrary columns -/

section CircuitEvents

variable (M : StarkModel F EF K) (sys : System F D)

/-- The constraint values of active circuit `p = (ci, pos)` at `x`, for arbitrary columns. -/
noncomputable def circRowVals (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K)
    (p : ℕ × ℕ) (cols : Columns K) (x : K) : Array K :=
  constraintVals M.base.toModel M.extData.d M.extData.table (sys.circuits.getD p.1 default)
    (pointRow (sys.circuits.getD p.1 default) (2 ^ logDegrees.getD p.2 0)
      (M.gen (logDegrees.getD p.2 0)) cols (shardPublics M β γ acc0 accs p.2) x)
    (deltaScaled M.extData.d (2 ^ logDegrees.getD p.2 0) (M.gen (logDegrees.getD p.2 0))
      (shardPublics M β γ acc0 accs p.2))

/-- Some constraint value of circuit `p` is not zero on some row, for the columns `cols`. -/
def CircCFail (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K) (p : ℕ × ℕ)
    (cols : Columns K) : Prop :=
  ∃ r < 2 ^ logDegrees.getD p.2 0, ∃ idx,
    (circRowVals M sys logDegrees β γ acc0 accs p cols
      (M.gen (logDegrees.getD p.2 0) ^ r)).getD idx 0 ≠ 0

/-- The constraints of circuit `p`, folded with `α`, are not zero on some row. -/
def CircAFail (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K) (p : ℕ × ℕ)
    (cols : Columns K) (α : K) : Prop :=
  ∃ r < 2 ^ logDegrees.getD p.2 0,
    foldAlpha α (circRowVals M sys logDegrees β γ acc0 accs p cols
      (M.gen (logDegrees.getD p.2 0) ^ r)) ≠ 0

/-- The folded constraints of circuit `p` at `ζ` are not the vanishing polynomial times the
quotient at `ζ`. -/
def CircZFail (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K) (p : ℕ × ℕ)
    (cols : Columns K) (α ζ : K) : Prop :=
  (compPoly M.base.toModel M.extData.d M.extData.table (sys.circuits.getD p.1 default)
      (2 ^ logDegrees.getD p.2 0) (M.gen (logDegrees.getD p.2 0)) cols
      (shardPublics M β γ acc0 accs p.2)
      (deltaScaled M.extData.d (2 ^ logDegrees.getD p.2 0) (M.gen (logDegrees.getD p.2 0))
        (shardPublics M β γ acc0 accs p.2)) α).eval ζ ≠
    (ζ ^ 2 ^ logDegrees.getD p.2 0 - 1) *
      (quotientPoly M.extData.basis M.extData.d (2 ^ logDegrees.getD p.2 0)
        (sys.circuits.getD p.1 default).quotientDegree cols).eval ζ

/-- The number of quotient coordinates of a circuit. -/
def qwOf (c : Circuit F) : ℕ := c.quotientDegree * M.extData.d

/-- **Lemma C, constraint round, restricted.** Some active circuit fails some constraint for
every tuple of its Johnson ball whose coordinates satisfy `ok`. With `ok` always true this is
`ConstraintFailJ`; a condition fixed before the constraint challenge (such as the values of the
stage-1 columns at a pinning point) only removes tuples from the ball. -/
def ConstraintFailJW (ok : ℕ × ℕ → (ℕ → K[X]) → Prop) (θ : ℝ) (com : Compiled.Committed K D)
    (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K)
    (accs : Array K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    ∀ v : Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
      InBall M sys com active logDegrees stage1 stage2 quot θ p v → ok p (tupleAt v) →
        CircCFail M sys logDegrees β γ acc0 accs p
          (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) v)

/-- **Lemma C, `α` round, restricted.** Some active circuit has a non-zero folded constraint for
every tuple of its Johnson ball whose coordinates satisfy `ok`. -/
def AlphaFailJW (ok : ℕ × ℕ → (ℕ → K[X]) → Prop) (θ : ℝ) (com : Compiled.Committed K D)
    (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K)
    (accs : Array K) (α : K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    ∀ v : Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
      InBall M sys com active logDegrees stage1 stage2 quot θ p v → ok p (tupleAt v) →
        CircAFail M sys logDegrees β γ acc0 accs p
          (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) v)
          α

/-- **Lemma C, `ζ` round, restricted.** Some active circuit fails the check at `ζ` for every
tuple (with quotient) of its Johnson ball whose coordinates satisfy `ok`. -/
def ZetaFailJW (ok : ℕ × ℕ → (ℕ → K[X]) → Prop) (θ : ℝ) (com : Compiled.Committed K D)
    (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K)
    (accs : Array K) (α ζ : K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    ∀ w : Fin (w12 (sys.circuits.getD p.1 default) + qwOf M (sys.circuits.getD p.1 default)) →
        K[X],
      InBall M sys com active logDegrees stage1 stage2 quot θ p w → ok p (tupleAt w) →
        CircZFail M sys logDegrees β γ acc0 accs p
          (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) w)
          α ζ

/-- A condition on tuples that reads only the `pre`, `main` and `stage2` coordinates of the
circuit, so that it survives dropping the quotient coordinates. -/
def OkReads (ok : ℕ × ℕ → (ℕ → K[X]) → Prop) : Prop :=
  ∀ p (f g : ℕ → K[X]), (∀ i < w12 (sys.circuits.getD p.1 default), f i = g i) → ok p f → ok p g

/-- **Lemma C, constraint round.** Some active circuit fails some constraint for *every* tuple
of its Johnson ball. -/
def ConstraintFailJ (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    ∀ v : Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
      InBall M sys com active logDegrees stage1 stage2 quot θ p v →
        CircCFail M sys logDegrees β γ acc0 accs p
          (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) v)

/-- **Lemma C, `α` round.** Some active circuit has a non-zero folded constraint for *every*
tuple of its Johnson ball. -/
def AlphaFailJ (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K)
    (α : K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    ∀ v : Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
      InBall M sys com active logDegrees stage1 stage2 quot θ p v →
        CircAFail M sys logDegrees β γ acc0 accs p
          (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) v)
          α

/-- **Lemma C, `ζ` round.** Some active circuit fails the check at `ζ` for *every* tuple (with
quotient) of its Johnson ball. -/
def ZetaFailJ (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K)
    (α ζ : K) : Prop :=
  ∃ p ∈ (activeIndices active).zipIdx,
    ∀ w : Fin (w12 (sys.circuits.getD p.1 default) + qwOf M (sys.circuits.getD p.1 default)) →
        K[X],
      InBall M sys com active logDegrees stage1 stage2 quot θ p w →
        CircZFail M sys logDegrees β γ acc0 accs p
          (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) w)
          α ζ

variable {M sys}

omit [DecidableEq K] in
private theorem circRowVals_congr {logDegrees : Array ℕ} {β γ acc0 : K} {accs : Array K}
    {p : ℕ × ℕ} {cols cols' : Columns K} (hpre : cols.pre = cols'.pre)
    (hmain : cols.main = cols'.main) (hs2 : cols.stage2 = cols'.stage2) :
    circRowVals M sys logDegrees β γ acc0 accs p cols =
      circRowVals M sys logDegrees β γ acc0 accs p cols' := by
  funext x
  unfold circRowVals pointRow
  rw [hpre, hmain, hs2]

omit [DecidableEq K] in
/-- `CircAFail` reads only the `pre`, `main` and `stage2` columns. -/
theorem circAFail_congr {logDegrees : Array ℕ} {β γ acc0 : K} {accs : Array K}
    {p : ℕ × ℕ} {cols cols' : Columns K} {α : K} (hpre : cols.pre = cols'.pre)
    (hmain : cols.main = cols'.main) (hs2 : cols.stage2 = cols'.stage2) :
    CircAFail M sys logDegrees β γ acc0 accs p cols α ↔
      CircAFail M sys logDegrees β γ acc0 accs p cols' α := by
  unfold CircAFail
  rw [circRowVals_congr hpre hmain hs2]

/-- An entry of a list of numbers is at most their maximum. -/
private theorem le_foldr_maxJ {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

omit [FieldOps F] [TwoAdicOps F] in
/-- An active circuit of a bitmap no longer than the system is a circuit of the system. -/
theorem getD_mem_circuitsJ {sys : System F D} {active : Array Bool}
    (hact : active.size ≤ sys.circuits.size) {p : ℕ × ℕ}
    (hp : p ∈ (activeIndices active).zipIdx) :
    sys.circuits.getD p.1 default ∈ sys.circuits.toList := by
  have hmem : p.1 ∈ activeIndices active :=
    List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
  simp only [activeIndices, List.mem_filter, List.mem_range] at hmem
  have hlt : p.1 < sys.circuits.size := lt_of_lt_of_le hmem.1 hact
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
  exact Array.getElem_mem_toList hlt

omit [FieldOps F] [TwoAdicOps F] in
/-- The trace of an active circuit sits in the first domain of the opening. -/
theorem height_le_logMaxHeight_of_mem {sys : System F D} {d : ℕ} {active : Array Bool}
    {logDegrees : Array ℕ} {p : ℕ × ℕ} (hp : p ∈ (activeIndices active).zipIdx) :
    logDegrees.getD p.2 0 + sys.fri.logBlowup ≤
      logMaxHeight sys.fri.logBlowup (starkShape sys d active logDegrees) := by
  have hmem : (⟨logDegrees.getD p.2 0, (sys.circuits.getD p.1 default).mainWidth, 2⟩ :
      MatrixShape) ∈ (starkShape sys d active logDegrees).flatten := by
    rw [starkShape, List.flatten_append, List.flatten_cons]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  exact Cryptix.CertiFRI.Exec.le_logMaxHeight hmem

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
/-- The trivial condition reads nothing. -/
theorem okReads_true : OkReads sys (K := K) fun _ _ => True := fun _ _ _ _ h => h

theorem constraintFailJ_iff {θ : ℝ} {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K} {accs : Array K} :
    ConstraintFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs ↔
      ConstraintFailJW M sys (fun _ _ => True) θ com active logDegrees stage1 stage2 quot β γ
        acc0 accs := by
  simp [ConstraintFailJ, ConstraintFailJW]

theorem alphaFailJ_iff {θ : ℝ} {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K} {accs : Array K} {α : K} :
    AlphaFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs α ↔
      AlphaFailJW M sys (fun _ _ => True) θ com active logDegrees stage1 stage2 quot β γ
        acc0 accs α := by
  simp [AlphaFailJ, AlphaFailJW]

theorem zetaFailJ_iff {θ : ℝ} {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K} {accs : Array K} {α ζ : K} :
    ZetaFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs α ζ ↔
      ZetaFailJW M sys (fun _ _ => True) θ com active logDegrees stage1 stage2 quot β γ
        acc0 accs α ζ := by
  simp [ZetaFailJ, ZetaFailJW]

/-- **The constraint challenge (Johnson), restricted.** If some active circuit fails some
constraint for every tuple of its Johnson ball satisfying `ok`, then for all but a fraction
`L * (constraintBound - 1) / |K|` of the `α` it has a non-zero folded constraint for every such
tuple. -/
theorem fractionLE_alphaFailJW [Fintype K] {ok : ℕ × ℕ → (ℕ → K[X]) → Prop} {θ : ℝ} {L : ℕ}
    {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (h : ConstraintFailJW M sys ok θ com active logDegrees stage1 stage2 quot β γ acc0 accs) :
    FractionLE
      (fun α : K =>
        ¬ AlphaFailJW M sys ok θ com active logDegrees stage1 stage2 quot β γ acc0 accs α)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  obtain ⟨p, hp, hall⟩ := h
  obtain ⟨S, hS, hmemS⟩ := exists_ballFinset (M := M) (sys := sys) com active logDegrees stage1
    stage2 quot p (w12 (sys.circuits.getD p.1 default)) hθ0 hθ1 hgap hL
    ((height_le_logMaxHeight_of_mem hp).trans htwo)
  have hone : ∀ v ∈ S, FractionLE (fun α : K =>
      (InBall M sys com active logDegrees stage1 stage2 quot θ p v ∧ ok p (tupleAt v)) ∧
        ¬ CircAFail M sys logDegrees β γ acc0 accs p
          (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) v)
          α)
      ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K) := by
    intro v _
    by_cases hv : InBall M sys com active logDegrees stage1 stage2 quot θ p v ∧ ok p (tupleAt v)
    · obtain ⟨r, hr, idx, hne⟩ := hall v hv.1 hv.2
      have hsize : (circRowVals M sys logDegrees β γ acc0 accs p
          (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) v)
          (M.gen (logDegrees.getD p.2 0) ^ r)).size ≤ constraintBound sys M.extData.d := by
        rw [circRowVals, size_constraintVals]
        exact le_foldr_maxJ (List.mem_map_of_mem
          (f := fun c : Circuit F =>
            c.graph.zeros.size + lookupGroups c.graph.lookups.size c.lookupGroupSize *
              M.extData.d)
          (getD_mem_circuitsJ hact hp))
      have hle : (((circRowVals M sys logDegrees β γ acc0 accs p
          (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default)) v)
          (M.gen (logDegrees.getD p.2 0) ^ r)).size - 1 : ℕ) : ℝ) / Fintype.card K ≤
          ((constraintBound sys M.extData.d - 1 : ℕ) : ℝ) / Fintype.card K :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hsize 1))
          (Nat.cast_nonneg _)
      refine ((fractionLE_foldAlpha _ ⟨idx, hne⟩).mono_left fun α hα' => ?_).mono_right hle
      by_contra hfold
      exact hα'.2 ⟨r, hr, hfold⟩
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun α h => hv h.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun α hα => ?_
  by_contra hno
  refine hα ⟨p, hp, fun v hv hok => ?_⟩
  by_contra hfail
  exact hno ⟨v, hmemS v hv, ⟨hv, hok⟩, hfail⟩

/-- **The constraint challenge (Johnson).** If some active circuit fails some constraint for
every tuple of its Johnson ball, then for all but a fraction `L * (constraintBound - 1) / |K|` of
the `α` it has a non-zero folded constraint for every tuple of its Johnson ball. -/
theorem fractionLE_alphaFailJ [Fintype K] {θ : ℝ} {L : ℕ} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (h : ConstraintFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs) :
    FractionLE
      (fun α : K => ¬ AlphaFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs α)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
  (fractionLE_alphaFailJW hθ0 hθ1 hgap hL htwo hact (constraintFailJ_iff.mp h)).mono_left
    fun _ hα hA => hα (alphaFailJ_iff.mpr hA :
      AlphaFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs _)

/-- **The out-of-domain point (Johnson), restricted.** If some active circuit has a non-zero
folded constraint for every tuple of its Johnson ball satisfying `ok`, and `ok` reads only the
`pre`, `main` and `stage2` coordinates, then for all but a fraction `L * zetaBound / |K|` of the
`ζ` it fails the check at `ζ` for every such tuple (with quotient). -/
theorem fractionLE_zetaFailJW [Fintype K] {ok : ℕ × ℕ → (ℕ → K[X]) → Prop} {θ : ℝ} {L : ℕ}
    {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} {α : K} (hok : OkReads sys ok) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwoS : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    (h : AlphaFailJW M sys ok θ com active logDegrees stage1 stage2 quot β γ acc0 accs α) :
    FractionLE
      (fun ζ : K =>
        ¬ ZetaFailJW M sys ok θ com active logDegrees stage1 stage2 quot β γ acc0 accs α ζ)
      (L * (zetaBound sys / Fintype.card K)) := by
  obtain ⟨p, hp, hall⟩ := h
  set c := sys.circuits.getD p.1 default
  set k := logDegrees.getD p.2 0
  have hh : k + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
    (height_le_logMaxHeight_of_mem hp).trans htwoS
  obtain ⟨S, hS, hmemS⟩ := exists_ballFinset (M := M) (sys := sys) com active logDegrees stage1
    stage2 quot p (w12 c + qwOf M c) hθ0 hθ1 hgap hL hh
  have hprim : IsPrimitiveRoot (M.gen k) (2 ^ k) :=
    M.generator _ ((Nat.le_add_right _ _).trans hh)
  have hbound : (c.zetaDegree (2 ^ k) (2 ^ k) : ℝ) / Fintype.card K ≤
      zetaBound sys / Fintype.card K := by
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact (le_foldr_maxJ (List.mem_map_of_mem
      (f := fun k => c.zetaDegree (2 ^ k) (2 ^ k))
      (List.mem_range.mpr (Nat.lt_succ_of_le (hdeg p.2))))).trans
      (le_foldr_maxJ (List.mem_map_of_mem
        (f := fun c : Circuit F =>
          ((List.range (sys.maxLogDegree + 1)).map fun k =>
            c.zetaDegree (2 ^ k) (2 ^ k)).foldr max 0)
        (getD_mem_circuitsJ hact hp)))
  have hone : ∀ w ∈ S, FractionLE (fun ζ : K =>
      (InBall M sys com active logDegrees stage1 stage2 quot θ p w ∧ ok p (tupleAt w)) ∧
        ¬ CircZFail M sys logDegrees β γ acc0 accs p (colsOfTuple c (qwOf M c) w) α ζ)
      (zetaBound sys / Fintype.card K) := by
    intro w _
    by_cases hw : InBall M sys com active logDegrees stage1 stage2 quot θ p w ∧ ok p (tupleAt w)
    · have hA := hall (projTuple c w) (inBall_projTuple hw.1)
        (hok p _ _ (fun i hi => (tupleAt_projTuple c w hi).symm) hw.2)
      obtain ⟨hpre, hmain, hs2⟩ := colsOfTuple_projTuple c (qwOf M c) w
      obtain ⟨r, -, hne⟩ := (circAFail_congr hpre hmain hs2).mp hA
      refine ((fractionLE_zeta (n := 2 ^ k) M.base.toModel M.extData.basis M.extData.d
        M.extData.table c (M.gen k) (degLE_colsOfTuple c (qwOf M c) hw.1.1)
        (shardPublics M β γ acc0 accs p.2)
        (deltaScaled M.extData.d (2 ^ k) (M.gen k) (shardPublics M β γ acc0 accs p.2)) α
        ⟨M.gen k ^ r, ?_, ?_⟩).mono_left fun ζ hζ' => ?_).mono_right hbound
      · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      · rw [eval_compPoly]; exact hne
      · by_contra hfail; exact hζ'.2 hfail
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun ζ h => hw h.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun ζ hζ => ?_
  by_contra hno
  refine hζ ⟨p, hp, fun w hw hok' => ?_⟩
  by_contra hfail
  exact hno ⟨w, hmemS w hw, ⟨hw, hok'⟩, hfail⟩

/-- **The out-of-domain point (Johnson).** If some active circuit has a non-zero folded
constraint for every tuple of its Johnson ball, then for all but a fraction
`L * zetaBound / |K|` of the `ζ` it fails the check at `ζ` for every tuple (with quotient) of its
Johnson ball. -/
theorem fractionLE_zetaFailJ [Fintype K] {θ : ℝ} {L : ℕ} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} {α : K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwoS : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    (h : AlphaFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs α) :
    FractionLE
      (fun ζ : K =>
        ¬ ZetaFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs α ζ)
      (L * (zetaBound sys / Fintype.card K)) :=
  (fractionLE_zetaFailJW okReads_true hθ0 hθ1 hgap hL htwoS hact hdeg
    (alphaFailJ_iff.mp h)).mono_left fun _ hζ hZ => hζ (zetaFailJ_iff.mpr hZ :
      ZetaFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs α _)

end CircuitEvents

end Cryptix.CertiFRI.Exec.Stark
