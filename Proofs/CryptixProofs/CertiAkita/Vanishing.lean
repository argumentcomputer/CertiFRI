import CryptixProofs.CertiAkita.TaggedRate
import Cryptix.CertiAkita.Packing

/-!
# First loss of a nonzero residual under multilinear binding

If the Boolean table has a nonzero entry and its final evaluation is
zero, some draw takes a nonzero residual table to zero. At any fixed
prefix, a single nonzero adjacent pair determines at most one such draw.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Cryptix.CertiFRI.Oracle

variable {q : ℕ} [NeZero q]

def live (n : ℕ) (t : ℕ → Fin q) : Prop := ∃ i < 2^n, t i ≠ 0

/-- Bind the completed low coordinates, retaining a table on the remaining bits. -/
def reduce : List (Fin q) → (ℕ → Fin q) → ℕ → Fin q := Packing.collapse

def vanishes (n : ℕ) (t : ℕ → Fin q) (pre : List (Fin q)) (r : Fin q) : Prop :=
  let a := reduce pre t
  pre.length < n ∧ live (n-pre.length) a ∧ ¬live (n-pre.length-1) (bindBit r a)

private theorem lerp_root (hq : Nat.Prime q) (r s x y : Fin q)
    (nonzero : x ≠ 0 ∨ y ≠ 0) (hr : lerp r x y = 0) (hs : lerp s x y = 0) : r = s := by
  unfold lerp at hr hs
  have h : (r-s) * (y-x) = 0 := by grind only
  have hd : q ∣ (r-s).val * (y-x).val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
  rcases hq.dvd_mul.mp hd with h₁ | h₂
  · have hz : r-s = 0 := Fin.ext (Nat.eq_zero_of_dvd_of_lt h₁ (r-s).isLt)
    grind only
  · have hz : y-x = 0 := Fin.ext (Nat.eq_zero_of_dvd_of_lt h₂ (y-x).isLt)
    grind only

private theorem vanishes_unique (hq : Nat.Prime q) (n : ℕ) (t : ℕ → Fin q)
    (pre : List (Fin q)) (r s : Fin q) (hr : vanishes n t pre r) (hs : vanishes n t pre s) :
    r = s := by
  obtain ⟨len, ⟨i, hi, hne⟩, gone⟩ := hr
  let j := i / 2
  have hj : j < 2^(n-pre.length-1) := by
    rw [show n-pre.length = n-pre.length-1+1 by omega, Nat.pow_succ] at hi
    unfold j
    omega
  let a := reduce pre t
  have nz : a (2*j) ≠ 0 ∨ a (2*j+1) ≠ 0 := by
    rcases show i = 2*j ∨ i = 2*j+1 by unfold j; omega with h | h
    · exact Or.inl (h ▸ hne)
    · exact Or.inr (h ▸ hne)
  refine lerp_root hq r s _ _ nz ?_ ?_
  · by_contra bad
    exact gone ⟨j, hj, bad⟩
  · by_contra bad
    exact hs.2.2 ⟨j, hj, bad⟩

/-- The rate counts the full tagged word, including failed draws. -/
theorem vanishes_rate (hq : Nat.Prime q) (n : ℕ) (t : ℕ → Fin q) (pre : List (Fin q)) :
    FractionLE (fun w : Word => fitsDraw q 1 w.2 = true ∧ vanishes n t pre (digit q w 0))
      (1 / (q : ℝ)) := by
  classical
  have small : (Finset.univ.filter (vanishes n t pre)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun r hr s hs => ?_
    exact vanishes_unique hq n t pre r s (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2
  simpa only [Nat.cast_one] using scalar_rate _ 1 small

/-- Locate the first loss in the supplied list, retaining each original
entry so the draw can be identified in an annotated transcript. -/
theorem vanishes_cut {α : Type} (read : α → Fin q) (xs : List α) (t : ℕ → Fin q)
    (nonzero : live xs.length t) (zero : mle (xs.map read) t = 0) :
    ∃ pre e post, xs = pre ++ e :: post ∧ vanishes xs.length t (pre.map read) (read e) := by
  induction xs generalizing t with
  | nil =>
    obtain ⟨i, hi, hne⟩ := nonzero
    have : i = 0 := by simpa using hi
    subst i
    exact (hne zero).elim
  | cons x xs ih =>
    by_cases next : live xs.length (bindBit (read x) t)
    · obtain ⟨pre, e, post, split, hit⟩ := ih _ next zero
      refine ⟨x :: pre, e, post, by rw [List.cons_append, split], ?_⟩
      simpa only [vanishes, List.length_cons, List.map_cons, reduce, Packing.collapse,
        Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub] using hit
    · refine ⟨[], x, xs, rfl, ?_⟩
      simpa only [vanishes, List.map_nil, List.length_nil, List.length_cons, Nat.sub_zero,
        Nat.succ_sub_one, reduce, Packing.collapse] using
        And.intro (Nat.zero_lt_succ xs.length) (And.intro nonzero next)

end Cryptix.CertiAkita.OracleReplay.Tagged
