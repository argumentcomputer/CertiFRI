import CryptixProofs.CertiAkita.QuadTraceEmbed
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Fin

/-!
# Raw quadratic trace at D = 4n

The powers act modulo 2D = 8n. The first half contributes positively
and the second half negatively by Xᴰ = −1. The two exponents at index j
are 8j+1 and 8j−1, with −1 represented by 8n−1 throughout.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadTrace

variable {F : Type*} [Field F] {n : ℕ}

def monomial (e : ℕ) (k : Fin (4*n)) : F :=
  (if k.val = e % (8*n) then 1 else 0) -
    (if k.val + 4*n = e % (8*n) then 1 else 0)

def sigma (e : ℕ) (C : Fin (4*n) → F) (k : Fin (4*n)) : F :=
  ∑ i : Fin (4*n), C i * monomial (e*i.val) k

def rawTrace (C : Fin (4*n) → F) (k : Fin (4*n)) : F :=
  ∑ j : Fin n, (sigma (8*j.val+1) C k + sigma (8*j.val+(8*n-1)) C k)

def scaleTrace (C : Fin (4*n) → F) (hn : 0 < n) : Fin (4*n) → F :=
  fun k => ((2*n : ℕ) : F) * embed (project hn C) k

def rawBasis (i : ℕ) (k : Fin (4*n)) : F :=
  ∑ j : Fin n, (monomial ((8*j.val+1)*i) k + monomial ((8*j.val+(8*n-1))*i) k)

theorem raw_sum (C : Fin (4*n) → F) (k : Fin (4*n)) :
    rawTrace C k = ∑ i : Fin (4*n), C i * rawBasis i.val k := by
  unfold rawTrace sigma rawBasis
  simp only [Finset.mul_sum,mul_add,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]

theorem monomial_mod {a b : ℕ} (k : Fin (4*n)) (eq : a ≡ b [MOD 8*n]) :
    (monomial a k : F) = monomial b k := by
  unfold Nat.ModEq at eq
  rw [monomial,monomial,eq]

theorem monomial_low (k : Fin (4*n)) {e : ℕ} (low : e < 4*n) :
    (monomial e k : F) = if k.val = e then 1 else 0 := by
  rw [monomial,Nat.mod_eq_of_lt (by omega : e < 8*n),
    ite_eq_right (by omega : k.val + 4*n ≠ e),sub_zero]

/-- Adding D to an exponent negates the coefficient at every address. -/
theorem monomial_flip (e : ℕ) (k : Fin (4*n)) :
    (monomial (e + 4*n) k : F) = -monomial e k := by
  have live := k.isLt
  have small := Nat.mod_lt e (by omega : 0 < 8*n)
  have switch :
      (k.val = (e+4*n) % (8*n) ↔ k.val + 4*n = e % (8*n)) ∧
      (k.val + 4*n = (e+4*n) % (8*n) ↔ k.val = e % (8*n)) := by
    rw [← Nat.mod_add_mod]
    by_cases early : e % (8*n) < 4*n
    · rw [Nat.mod_eq_of_lt (by omega : e % (8*n) + 4*n < 8*n)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : 8*n ≤ e % (8*n) + 4*n),
        Nat.mod_eq_of_lt (by omega : e % (8*n) + 4*n - 8*n < 8*n)]
      omega
  simp only [monomial,switch.1,switch.2,neg_sub]

end Cryptix.CertiAkita.QuadTrace
