import Cryptix.CertiAkita.Matrix

/-!
# Arbitrary dimension ring operations for Akita

A representative in (ℤ/qℤ)[X]/(X^d+1) is a function on exactly d
coefficient indices, low degree first. Evaluation of the unreduced
product is recovered from its negacyclic residue and its quotient.
All polynomial identities below hold over any nonzero modulus.
-/

namespace Cryptix.CertiAkita

abbrev Poly (q d : Nat) := Fin d → Fin q

namespace Poly

variable {q d : Nat} [NeZero q]

def sum : Nat → (Nat → Fin q) → Fin q
  | 0, _ => 0
  | n+1, f => sum n f + f n

theorem sum_congr (n : Nat) {f g : Nat → Fin q} (h : ∀ i, i < n → f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_zero (n : Nat) (f : Nat → Fin q) (h : ∀ i, i < n → f i = 0) :
    sum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih (fun i hi => h i (by omega)), h n (by omega)]; grind only

theorem sum_split (m n : Nat) (f : Nat → Fin q) :
    sum (m+n) f = sum m f + sum n (fun i => f (m+i)) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum]
    grind only

theorem sum_add (n : Nat) (f g : Nat → Fin q) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih]; grind only

theorem sum_scale (n : Nat) (a : Fin q) (f : Nat → Fin q) :
    sum n (fun i => a * f i) = a * sum n f := by
  induction n with
  | zero => simp [sum, Fin.mul_zero]
  | succ n ih => simp only [sum, ih]; grind only

theorem sum_swap (n m : Nat) (f : Nat → Nat → Fin q) :
    sum n (fun i => sum m (f i)) = sum m (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => symm; apply sum_zero; intros; rfl
  | succ n ih => simp only [sum, ih, sum_add]

def read (x : Poly q d) (i : Nat) : Fin q :=
  if h : i < d then x ⟨i,h⟩ else 0

def power (a : Fin q) : Nat → Fin q
  | 0 => 1
  | n+1 => power a n * a

theorem power_add (a : Fin q) (n m : Nat) :
    power a (n+m) = power a n * power a m := by
  induction m with
  | zero => simp [power]; grind only
  | succ m ih => simp only [power]; grind only

def eval (a : Fin q) (x : Poly q d) := sum d (fun i => power a i * read x i)

/-- Coefficient of X^k in the ordinary product. -/
def conv (x y : Poly q d) (k : Nat) : Fin q :=
  sum d fun i => if i ≤ k then read x i * read y (k-i) else 0

/-- The sign change uses X^d = -1. -/
def mul (x y : Poly q d) : Poly q d :=
  fun k => conv x y k.val - conv x y (d+k.val)

/-- High coefficients of the ordinary product, aligned to degree zero. -/
def quotient (x y : Poly q d) : Poly q d := fun k => conv x y (d+k.val)

private theorem shifted (a : Fin q) (x y : Poly q d) (i : Nat) (hi : i < d) :
    sum (d+d) (fun k =>
      power a k * (if i ≤ k then read x i * read y (k-i) else 0)) =
      power a i * read x i * eval a y := by
  let f := fun k => power a k * (if i ≤ k then read x i * read y (k-i) else 0)
  have hl : sum i f = 0 := by
    apply sum_zero
    intro k hk
    simp [f, Nat.not_le.mpr hk, Fin.mul_zero]
  have hr : sum (d-i) (fun j => f (i+(d+j))) = 0 := by
    apply sum_zero
    intro k _
    simp [f, read, show ¬d+k < d by omega, Fin.mul_zero]
  change sum (d+d) f = _
  rw [show d+d = i + (d+(d-i)) by omega, sum_split, hl, sum_split, hr,
      Fin.zero_add, Fin.add_zero, eval, ← sum_scale]
  apply sum_congr
  intro k _
  simp only [f, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, power_add]
  grind only

private theorem eval_conv (a : Fin q) (x y : Poly q d) :
    sum (d+d) (fun k => power a k * conv x y k) = eval a x * eval a y := by
  unfold conv
  simp only [← sum_scale]
  rw [sum_swap (d+d) d (fun k i =>
    power a k * (if i ≤ k then read x i * read y (k-i) else 0))]
  conv => rhs; rw [Fin.mul_comm]; unfold eval; rw [← sum_scale]
  apply sum_congr
  intro i hi
  rw [shifted a x y i hi]
  exact Fin.mul_comm _ _

/-- Quotient lift (111–112). Both the matrix and the fold carrier can
use this lemma, independently of their choice of ring dimension. -/
theorem eval_mul (a : Fin q) (x y : Poly q d) :
    eval a x * eval a y =
      eval a (mul x y) + (power a d + 1) * eval a (quotient x y) := by
  rw [← eval_conv, sum_split, eval, eval, ← sum_scale, ← sum_add, ← sum_add]
  apply sum_congr
  intro k hk
  simp only [read, hk, ↓reduceDIte, mul, quotient, power_add]
  grind only

/-- Map the original two-coefficient implementation into this representation. -/
def ofPair (x : R q) : Poly q 2 := fun i => if i.val = 0 then x.re else x.im

theorem pair_mul (x y : R q) : mul (ofPair x) (ofPair y) = ofPair (x*y) := by
  funext i
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> simp [mul, conv, sum, read, ofPair] <;> grind

end Poly
end Cryptix.CertiAkita
