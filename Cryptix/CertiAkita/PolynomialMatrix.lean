import Cryptix.CertiAkita.Cyclotomic

/-!
# Setup matrices with arbitrary dimensions and ranks

A trusted scalar stream gives every row-major matrix view (35). The
height, width and polynomial dimension are part of the type. The lift
theorem works row by row, including the zero-column case.
-/

namespace Cryptix.CertiAkita

abbrev RingMatrix (q d rows cols : Nat) := Fin rows → Fin cols → Poly q d

namespace Poly

variable {q d n r : Nat} [NeZero q]

def setupMatrix (s : Nat → Fin q) (d rows cols : Nat) : RingMatrix q d rows cols :=
  fun i j k => s ((i.val * cols + j.val) * d + k.val)

omit [NeZero q] in
theorem setup_index (i : Fin r) (j : Fin n) (k : Fin d) :
    (i.val * n + j.val) * d + k.val < r * n * d := by
  have a : i.val * n + j.val < r * n := by
    have := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at this
    omega
  have := Nat.mul_le_mul_right d a
  rw [Nat.succ_mul] at this
  omega

omit [NeZero q] in
theorem setup_prefix {s t : Nat → Fin q} (d r n : Nat)
    (h : ∀ i, i < r*n*d → s i = t i) :
    setupMatrix s d r n = setupMatrix t d r n := by
  funext i j k
  exact h _ (setup_index i j k)

def column (f : Fin n → Poly q d) (i : Nat) : Poly q d :=
  if h : i < n then f ⟨i,h⟩ else fun _ => 0

def addRows (n : Nat) (f : Nat → Poly q d) : Poly q d :=
  fun k => sum n fun j => f j k

def action (A : RingMatrix q d r n) (x : Fin n → Poly q d) (i : Fin r) : Poly q d :=
  addRows n (fun j => mul (column (A i) j) (column x j))

def carry (A : RingMatrix q d r n) (x : Fin n → Poly q d) (i : Fin r) : Poly q d :=
  addRows n (fun j => quotient (column (A i) j) (column x j))

def scan (a : Fin q) (A : RingMatrix q d r n) (x : Fin n → Poly q d) (i : Fin r) :=
  sum n (fun j => eval a (column (A i) j) * eval a (column x j))

theorem eval_addRows (a : Fin q) (n : Nat) (f : Nat → Poly q d) :
    eval a (addRows n f) = sum n (fun j => eval a (f j)) := by
  unfold eval
  rw [sum_swap n d (fun j k => power a k * read (f j) k)]
  apply sum_congr
  intro i hi
  simp only [read, hi, ↓reduceDIte, addRows, sum_scale]

theorem scan_eq (a : Fin q) (A : RingMatrix q d r n) (x : Fin n → Poly q d) (i : Fin r) :
    scan a A x i = eval a (action A x i) + (power a d + 1) * eval a (carry A x i) := by
  simp only [scan, action, carry, eval_mul, eval_addRows, sum_add, sum_scale]

def mix (a : Fin q) (x y : Poly q d) : Poly q d := fun k => a * x k + y k

theorem read_mix (a : Fin q) (x y : Poly q d) (i : Nat) :
    read (mix a x y) i = a * read x i + read y i := by
  simp only [read, mix]
  split <;> grind only

theorem conv_mix (a : Fin q) (z x y : Poly q d) (i : Nat) :
    conv z (mix a x y) i = a * conv z x i + conv z y i := by
  unfold conv
  rw [← sum_scale, ← sum_add]
  apply sum_congr
  intro k _
  rw [read_mix]
  split <;> grind only

theorem mul_mix (a : Fin q) (z x y : Poly q d) :
    mul z (mix a x y) = mix a (mul z x) (mul z y) := by
  funext i
  simp only [mul, mix, conv_mix]
  grind only

theorem action_mix (A : RingMatrix q d r n) (a : Fin q)
    (x y : Fin n → Poly q d) (i : Fin r) :
    action A (fun j => mix a (x j) (y j)) i = mix a (action A x i) (action A y i) := by
  funext k
  change sum n _ = a * sum n _ + sum n _
  rw [← sum_scale, ← sum_add]
  apply sum_congr
  intro j hj
  simp only [column, hj, ↓reduceDIte, mul_mix]
  rfl

end Poly
end Cryptix.CertiAkita
