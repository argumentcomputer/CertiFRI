import Cryptix.CertiAkita.FoldExtract
import CryptixProofs.CertiAkita.QuantumUnion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# The sign-flip path through one packing fold

A uniformly drawn vector supplies the first challenge. At step `i` flip
only sign `i`. Each step separately preserves the uniform distribution
because flipping a fixed prefix is an involution. The full path is
correlated and uses just one initial vector. Each adjacent pair meets
the deterministic extractor's challenge requirement.
-/

namespace Cryptix.CertiAkita.Quantum

open FoldExtract

/-- Identify the four signed monomials by their public two-bit indices. -/
def signEquiv : Sign ≃ Fin 4 where
  toFun := Sign.toFin
  invFun := Sign.ofFin
  left_inv := Sign.ofFin_toFin
  right_inv := Sign.toFin_ofFin

instance : Fintype Sign := Fintype.ofEquiv (Fin 4) signEquiv.symm

theorem sign_card : Fintype.card Sign = 4 := by
  rw [Fintype.card_congr signEquiv, Fintype.card_fin]

variable {q : Nat} (p : Params q)

theorem challenge_card : Fintype.card (Challenge p) = 4 ^ p.count := by
  change Fintype.card (Fin p.count → Sign) = _
  rw [Fintype.card_fun, sign_card, Fintype.card_fin]

/-- The vector at time `k` differs from the initial vector at indices below `k`. -/
def chain (c : Challenge p) (k : Fin (p.count + 1)) : Challenge p :=
  fun j => if j.val < k.val then (c j).flip else c j

@[simp] theorem chain_zero (c : Challenge p) : chain p c 0 = c := by
  funext j
  simp [chain]

theorem chain_step (c : Challenge p) (i : Fin p.count) :
    chain p c i.succ = change p (chain p c i.castSucc) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [chain]
  · have hn : j.val ≠ i.val := fun e => h (Fin.ext e)
    have e : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [chain, change, h, e]

theorem chain_involutive (k : Fin (p.count + 1)) :
    Function.Involutive (fun c => chain p c k) := by
  intro c
  funext j
  by_cases h : j.val < k.val <;> simp [chain, h]

def chainEquiv (k : Fin (p.count + 1)) : Equiv.Perm (Challenge p) :=
  (chain_involutive p k).toPerm

/-- Reindex a uniform sum by the challenge used at one fixed step. -/
theorem chain_sum {M : Type*} [AddCommMonoid M] (k : Fin (p.count + 1))
    (f : Challenge p → M) : ∑ c, f (chain p c k) = ∑ c, f c :=
  Equiv.sum_comp (chainEquiv p k) f

/-- Summing the losses at all steps over the original uniform draw. -/
theorem chain_sum_all (f : Challenge p → ℝ) :
    ∑ c, ((List.ofFn (chain p c)).map f).sum =
      (p.count + 1 : ℝ) * ∑ c, f c := by
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rw [Finset.sum_comm]
  simp only [chain_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- The total accepting mass for the coherent chain. Divide both sides by
the number of starting vectors to obtain the success bound for one
uniform draw. Each step uses the previous unnormalized accepting state. -/
theorem chain_union_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Challenge p → H → H)
    (hP : ∀ c x y, inner ℝ (P c x) (y - P c y) = 0)
    (ψ : H) (hψ : ‖ψ‖ ^ 2 = 1) :
    (∑ c, ‖sequential P ψ (List.ofFn (chain p c))‖ ^ 2) ≥
      (Fintype.card (Challenge p) : ℝ) -
        4 * (p.count + 1 : ℝ) * ∑ c, (1 - ‖P c ψ‖ ^ 2) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun c _ =>
    union_bound P hP ψ (List.ofFn (chain p c))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, chain_sum_all] at h
  simp only [hψ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    residual_sq P hP, ← mul_assoc] at h
  exact sub_le_comm.mp h

end Cryptix.CertiAkita.Quantum
