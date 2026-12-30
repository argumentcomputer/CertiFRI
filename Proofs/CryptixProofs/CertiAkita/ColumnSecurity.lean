import Cryptix.CertiAkita.ColumnCheck
import CryptixProofs.CertiAkita.ColumnRoots
import CryptixProofs.CertiAkita.ColumnUniform
import CryptixProofs.CertiAkita.Fp128Prime
import CryptixProofs.CertiAkita.ChallengeBounds
import CryptixProofs.CertiAkita.MarkedQuery

/-!
# QROM error of the column reduction

The key may be chosen by the quantum prover. Each key must already fix
the table, row coordinates and all targets. This is the column reduction
only. A commitment theorem must justify using that fixed table.

We first bound the original individual check. We then analyze a separate
three-point experiment on a 512-bit oracle and explicitly retain the
probability of accepting any false scalar opening.
-/

noncomputable section

namespace Cryptix.CertiAkita.ColumnBatch

open Cryptix.CertiBlake2b Cryptix.CertiFRI.Oracle Fp128
open scoped Fin.CommRing
set_option exponentiation.threshold 512

private theorem curve_succ (n : ℕ) (r : F) :
    curve (n+1) r = r :: curve n (r*r) := by
  induction n with
  | zero => simp [curve]
  | succ n ih =>
    rw [curve, ih, List.cons_append, Nat.pow_succ', pow_mul, pow_two]
    rfl

theorem powers_eq (n : ℕ) (r : F) : powers n r = curve n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [powers, ih, curve_succ]

/-- All data needed to evaluate the reduction at a single, fixed key.
The table includes the padding and is used only in the analysis. -/
structure Prefix where
  z : List F
  v : Vector F 20
  table : ℕ → F

namespace Prefix

variable (a : Prefix)

/-- Include every padded column in the test. -/
def wrong := ∃ j < 2^6, targets a.z a.table j ≠ padded a.v j

def exactAt (r : List F) (value : F) : Bool := mle r a.table == value

/-- The bad event even with exact replies to all three opening requests. -/
def missed (d : Digest64) := a.wrong ∧ checkThree a.z a.v a.exactAt d = true

private def agrees (r : F) : Prop :=
  mle (a.z ++ curve 6 r) a.table = expected (curve 6 r) (padded a.v)

private theorem word_hit {u : Qrom.Word} (h : checkWord a.z a.v a.exactAt u = true) :
    Qrom.sample a.agrees u := by
  unfold checkWord at h
  split at h
  · next hlt =>
    exact ⟨hlt, by simpa only [agrees, powers_eq, exactAt, beq_iff_eq] using h⟩
  · contradiction

theorem missed_rate : FractionLE a.missed ((63 : ℝ)^3 / 2^384) := by
  by_cases h : a.wrong
  · obtain ⟨j,hj,hne⟩ := h
    let _ : DecidablePred a.agrees := fun r => by unfold agrees; infer_instance
    have bound : (Finset.univ.filter a.agrees).card ≤ 63 :=
      curve_roots q_prime a.z 6 a.table (padded a.v) j hj hne
    refine (Qrom.triple_rate a.agrees 63 bound).mono_left ?_
    rintro d ⟨_,ok⟩
    simp only [checkThree, Bool.and_eq_true] at ok
    exact ⟨a.word_hit ok.1.1, a.word_hit ok.1.2, a.word_hit ok.2⟩
  · exact (FractionLE.false.mono_left fun _ h' => h h'.1).mono_right (by positivity)

/-- If the callback accepts a false scalar, the PCS must account for it.
Here the quantified point is restricted to an actual request. -/
def falseOpening (verify : List F → F → Bool) (d : Digest64) : Prop :=
  let u := Qrom.unpack d
  ∃ w ∈ [u.1, u.2.1, u.2.2.1],
    checkWord a.z a.v verify w = true ∧ checkWord a.z a.v a.exactAt w ≠ true

theorem split (verify : List F → F → Bool) (d : Digest64)
    (h : a.wrong ∧ checkThree a.z a.v verify d = true) :
    a.falseOpening verify d ∨ a.missed d := by
  classical
  by_cases bad : a.falseOpening verify d
  · exact Or.inl bad
  right
  obtain ⟨hw,ok⟩ := h
  refine ⟨hw, ?_⟩
  simp only [checkThree, Bool.and_eq_true] at ok ⊢
  have good : ∀ w ∈ [(Qrom.unpack d).1, (Qrom.unpack d).2.1, (Qrom.unpack d).2.2.1],
      checkWord a.z a.v verify w = true → checkWord a.z a.v a.exactAt w = true := by
    intro w mem hv
    exact of_not_not fun no => bad ⟨w,mem,hv,no⟩
  exact ⟨⟨good _ (by simp) ok.1.1, good _ (by simp) ok.1.2⟩, good _ (by simp) ok.2⟩

end Prefix

variable {X W : Type} [Fintype X] [DecidableEq X] [Fintype W]
  (data : X → Prefix) (key : W → X) (x₀ : X)

include x₀

/-- The original six independent coordinates as a uniform field-vector answer.
This has its own quantitative bound, without a 128-bit label. -/
theorem uniform_qrom (A : Qrom.Prover X (Fin 6 → F) W)
    (op : (Fin 6 → F) → Equiv.Perm (Fin 6 → F))
    (hop : ∀ u, op u 0 = u) (Q : ℕ) :
    Qrom.probability A op Q (fun w H =>
      let a := data (key w)
      uniformHit a.z 6 a.table (padded a.v) (H (key w))) ≤
      16 * ((Q+2 : ℕ) : ℝ)^2 * (6 / (q : ℝ)) + 2 / (q : ℝ)^6 := by
  have b := Qrom.single_query key (fun x =>
    uniformHit (data x).z 6 (data x).table (padded (data x).v))
    (fun _ => uniformHit_rate Fp128.mul_eq_zero _ _ _ _) (by positivity) A op x₀ 0 hop Q
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using b

/-- Concrete rate, including the single classical recording cost. -/
theorem triple_qrom (A : Qrom.Prover X Digest64 W) (Q : ℕ) :
    Qrom.probability A Qrom.xor Q (fun w H => (data (key w)).missed (H (key w))) ≤
      16 * ((Q+2 : ℕ) : ℝ)^2 * (63^3 / 2^384) + 2 / 2^512 := by
  have b := Qrom.single_query key (fun x => (data x).missed) (fun x => (data x).missed_rate)
    (by positivity) A Qrom.xor x₀ Digest64.zero Qrom.xor_blank Q
  simpa only [Qrom.digest_card, Nat.cast_pow, Nat.cast_ofNat] using b

omit x₀ in
private theorem budget (Q : ℕ) :
    16 * ((Q+2 : ℕ) : ℝ)^2 * (63^3 / 2^384) + 2 / 2^512 ≤
      (((Q+1 : ℕ) : ℝ) / 2^128)^2 / 2 := by
  let N : ℝ := ((Q+1 : ℕ) : ℝ)
  have h : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_pos Q
  have hsq : 1 ≤ N^2 := one_le_pow₀ h
  have hQ : ((Q+2 : ℕ) : ℝ) ≤ 2*N := by unfold N; push_cast; linarith
  calc
    _ ≤ 16 * (2*N)^2 * (63^3 / 2^384) + 2 / 2^512 * N^2 := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) hsq
    _ = (64 * (63^3 / 2^384) + 2 / 2^512) * N^2 := by ring
    _ ≤ (1 / (2^128)^2 / 2) * N^2 := by
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg N)
    _ = (N / 2^128)^2 / 2 := by ring

/-- Half of the 128-bit curve, charged only to the column-batching error.
The extra query for the final unitary is absorbed into the constants. -/
theorem column_qrom_128 (A : Qrom.Prover X Digest64 W) (Q : ℕ) :
    Qrom.probability A Qrom.xor Q (fun w H => (data (key w)).missed (H (key w))) ≤
      (((Q+1 : ℕ) : ℝ) / 2^128)^2 / 2 :=
  (triple_qrom data key x₀ A Q).trans (budget Q)

/-- Explicit nontrivial subrange of the quantum query curve. -/
theorem column_qrom_64_queries (A : Qrom.Prover X Digest64 W) (Q : ℕ)
    (hQ : Q + 1 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (fun w H => (data (key w)).missed (H (key w))) ≤
      1 / 2^129 := by
  have h : ((Q+1 : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast hQ
  refine (column_qrom_128 data key x₀ A Q).trans ?_
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 / 2 := by gcongr
    _ = _ := by norm_num

/-- A callback can use arbitrary proofs and can depend on the same oracle.
Its actual false-opening event is charged in full, without independence. -/
theorem checkThree_reduction (A : Qrom.Prover X Digest64 W) (Q : ℕ)
    (verify : W → (X → Digest64) → List F → F → Bool) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      let a := data (key w)
      a.wrong ∧ checkThree a.z a.v (verify w H) (H (key w)) = true) ≤
    Qrom.probability A Qrom.xor Q (fun w H =>
      (data (key w)).falseOpening (verify w H) (H (key w))) +
      (((Q+1 : ℕ) : ℝ) / 2^128)^2 / 2 := by
  refine le_trans ?_ (add_le_add le_rfl (column_qrom_128 data key x₀ A Q))
  exact Qrom.probability_split A Qrom.xor Q _ _ _ fun w H => (data (key w)).split _ _

end Cryptix.CertiAkita.ColumnBatch
