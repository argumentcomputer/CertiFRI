import Cryptix.CertiAkita.PolynomialMatrix

/-!
# Ring laws and matrix folding for arbitrary dimensions

Monomials span the executable coefficient vectors. Multiplying three
monomials incurs zero, one or two negacyclic wraps, independent of how
they are grouped. This proves the product laws directly on `Poly.mul`
and lets an arbitrary ring challenge pass through a matrix action.
-/

namespace Cryptix.CertiAkita.Poly

variable {q d : Nat} [NeZero q]

def add (x y : Poly q d) : Poly q d := fun k => x k + y k

def mono (i : Nat) (a : Fin q) : Poly q d :=
  fun k => if k.val = i then a else 0

theorem read_add (x y : Poly q d) (i : Nat) :
    read (add x y) i = read x i + read y i := by
  unfold read add
  split <;> simp

theorem add_mul (x y z : Poly q d) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  have hc (j : Nat) : conv (add x y) z j = conv x z j + conv y z j := by
    unfold conv
    rw [← sum_add]
    apply sum_congr
    intro i _
    rw [read_add]
    split <;> grind only
  funext k
  simp only [mul, add, hc]
  grind only

theorem mul_add (x y z : Poly q d) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  have h (a b : Poly q d) : mix 1 a b = add a b := by
    funext k
    simp [mix, add, Fin.one_mul]
  rw [← h y z, mul_mix, h]

theorem zero_mul (x : Poly q d) : mul (fun _ => 0) x = fun _ => 0 := by
  have hc (j : Nat) : conv (fun _ => 0) x j = 0 := by
    apply sum_zero
    intro i hi
    simp [read, hi, Fin.zero_mul]
  funext k
  simp [mul, hc]

theorem mul_zero (x : Poly q d) : mul x (fun _ => 0) = fun _ => 0 := by
  have hc (j : Nat) : conv x (fun _ => 0) j = 0 := by
    apply sum_zero
    intro i _
    simp [read, Fin.mul_zero]
  funext k
  simp [mul, hc]

/-- Induction on the number of live coefficients. -/
theorem mono_induction (P : Poly q d → Prop) (hz : P (fun _ => 0))
    (ha : ∀ x y, P x → P y → P (add x y))
    (hm : ∀ i, i < d → ∀ a, P (mono i a)) (x : Poly q d) : P x := by
  have step (n : Nat) (hn : n ≤ d) : P (fun k => if k.val < n then x k else 0) := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      have hi := ha _ _ (ih (by omega)) (hm n hn (x ⟨n, hn⟩))
      suffices h : (fun k : Fin d => if k.val < n+1 then x k else 0) =
          add (fun k => if k.val < n then x k else 0) (mono n (x ⟨n, hn⟩)) by rw [h]; exact hi
      funext k
      by_cases he : k.val = n
      · have hk : k = ⟨n, hn⟩ := Fin.ext he
        subst k
        simp [add, mono]
      · simp [add, mono, he, show k.val < n + 1 ↔ k.val < n by omega]
  simpa only [Fin.isLt, ite_true] using step d (Nat.le_refl _)

theorem sum_single {n i : Nat} (f : Nat → Fin q) (hi : i < n)
    (hz : ∀ j, j < n → j ≠ i → f j = 0) : sum n f = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum]
    by_cases he : i = n
    · subst i
      rw [sum_zero _ _ (fun j hj => hz j (by omega) (by omega)), Fin.zero_add]
    · rw [hz n (by omega) (by omega), Fin.add_zero]
      exact ih (by omega) (fun j hj => hz j (by omega))

theorem conv_mono {i j : Nat} (hi : i < d) (hj : j < d) (a b : Fin q) (k : Nat) :
    conv (mono (d := d) i a) (mono j b) k = if i+j = k then a*b else 0 := by
  unfold conv
  rw [sum_single _ hi]
  · by_cases he : i+j = k
    · subst k
      simp [read, mono, hi, hj]
    · by_cases hl : i ≤ k
      · simp [read, mono, hi, he, hl, show k-i ≠ j by omega, Fin.mul_zero]
      · simp [he, hl]
  · intro t ht hn
    simp [read, mono, ht, hn, Fin.zero_mul]

/-- Multiplication of two monomials reduces X^d to -1 at most once. -/
theorem mul_mono {i j : Nat} (hi : i < d) (hj : j < d) (a b : Fin q) :
    mul (mono (d := d) i a) (mono j b) =
      if i+j < d then mono (i+j) (a*b) else mono (i+j-d) (-(a*b)) := by
  funext k
  simp only [mul, conv_mono hi hj]
  by_cases h : i+j < d
  · simp [h, mono, show i+j ≠ d+k.val by omega, eq_comm]; grind only
  · have he : i+j = d+k.val ↔ k.val = i+j-d := by omega
    simp [h, mono, he, show i+j ≠ k.val by omega]
    split <;> grind only

theorem mul_comm (x y : Poly q d) : mul x y = mul y x := by
  refine mono_induction (fun z => mul z y = mul y z) ?_ ?_ ?_ x
  · rw [zero_mul, mul_zero]
  · intro a b ha hb
    rw [add_mul, mul_add, ha, hb]
  · intro i hi a
    refine mono_induction (fun z => mul (mono i a) z = mul z (mono i a)) ?_ ?_ ?_ y
    · rw [zero_mul, mul_zero]
    · intro v w hv hw
      rw [add_mul, mul_add, hv, hw]
    · intro j hj b
      rw [mul_mono hi hj, mul_mono hj hi, Nat.add_comm i j, Fin.mul_comm a b]

/-- The constant polynomial with value one. -/
def one : Poly q d := mono 0 1

theorem one_mul (x : Poly q d) : mul one x = x := by
  refine mono_induction (fun y => mul one y = y) (mul_zero _) ?_ ?_ x
  · intro y z hy hz
    rw [mul_add, hy, hz]
  · intro i hi a
    rw [one, mul_mono (Nat.zero_lt_of_lt hi) hi, Nat.zero_add, ite_eq_left hi, Fin.one_mul]

theorem mul_one (x : Poly q d) : mul x one = x := by rw [mul_comm, one_mul]

/-- Normal form of a product of three monomials. -/
private def reduceThree (n : Nat) (a : Fin q) : Poly q d :=
  if n < d then mono n a
  else if n < d+d then mono (n-d) (-a)
  else mono (n-d-d) a

private theorem mul_three {i j k : Nat} (hi : i < d) (hj : j < d) (hk : k < d)
    (a b c : Fin q) :
    mul (mul (mono (d := d) i a) (mono j b)) (mono k c) =
      reduceThree (i+j+k) (a*b*c) := by
  rw [mul_mono hi hj]
  split
  · next h =>
    rw [mul_mono h hk, reduceThree, ite_eq_left (show i+j+k < d+d by omega)]
  · have ht : i+j-d < d := by omega
    rw [mul_mono ht hk, reduceThree, ite_eq_right (show ¬i+j+k < d by omega),
      show i+j-d+k = i+j+k-d by omega, show -(a*b)*c = -(a*b*c) by grind only,
      show -(-(a*b*c)) = a*b*c by grind only]
    split <;> split <;> first | rfl | omega

theorem mul_assoc (x y z : Poly q d) : mul (mul x y) z = mul x (mul y z) := by
  refine mono_induction (fun w => mul (mul w y) z = mul w (mul y z)) ?_ ?_ ?_ x
  · rw [zero_mul, zero_mul, zero_mul]
  · intro a b ha hb
    rw [add_mul, add_mul, ha, hb, add_mul]
  · intro i hi a
    let u := mono (d := d) i a
    refine mono_induction (fun w => mul (mul u w) z = mul u (mul w z)) ?_ ?_ ?_ y
    · rw [zero_mul, mul_zero, zero_mul]
    · intro b c hb hc
      rw [mul_add, add_mul, hb, hc, add_mul, mul_add]
    · intro j hj b
      let v := mono (d := d) j b
      refine mono_induction (fun w => mul (mul u v) w = mul u (mul v w)) ?_ ?_ ?_ z
      · rw [mul_zero, mul_zero, mul_zero]
      · intro w t hw ht
        rw [mul_add, hw, ht, mul_add, mul_add]
      · intro k hk c
        unfold u v
        rw [mul_comm (mono i a) (mul _ _), mul_three hi hj hk, mul_three hj hk hi,
          Nat.add_assoc i j k, Nat.add_comm i (j+k), Fin.mul_assoc a b c,
          Fin.mul_comm a (b*c)]

theorem mul_addRows (c : Poly q d) (n : Nat) (f : Nat → Poly q d) :
    mul c (addRows n f) = addRows n (fun j => mul c (f j)) := by
  induction n with
  | zero => exact mul_zero _
  | succ n ih =>
    change mul c (add (addRows n f) (f n)) =
      add (addRows n (fun j => mul c (f j))) (mul c (f n))
    rw [mul_add, ih]

variable {r n : Nat}

theorem action_add (A : RingMatrix q d r n) (x y : Fin n → Poly q d) (i : Fin r) :
    action A (fun j => add (x j) (y j)) i = add (action A x i) (action A y i) := by
  funext k
  change sum n _ = sum n _ + sum n _
  rw [← sum_add]
  apply sum_congr
  intro j hj
  simp only [column, hj, ↓reduceDIte, mul_add]
  rfl

theorem action_mul (A : RingMatrix q d r n) (c : Poly q d) (x : Fin n → Poly q d) (i : Fin r) :
    action A (fun j => mul c (x j)) i = mul c (action A x i) := by
  unfold action
  rw [mul_addRows]
  funext k
  apply sum_congr
  intro j hj
  simp only [column, hj, ↓reduceDIte]
  rw [← mul_assoc, mul_comm (A i _), mul_assoc]

/-- Inner consistency (104) for any number of source blocks, matrix
dimensions and ring challenges. Both sides use the same challenge per block. -/
theorem action_exchange (A : RingMatrix q d r n) (b : Nat)
    (c : Nat → Poly q d) (s : Nat → Fin n → Poly q d) (i : Fin r) :
    action A (fun j => addRows b (fun t => mul (c t) (s t j))) i =
    addRows b (fun t => mul (c t) (action A (s t) i)) := by
  induction b with
  | zero =>
    funext k
    apply sum_zero
    intro j hj
    simp only [column, hj, ↓reduceDIte]
    exact congrFun (mul_zero _) k
  | succ b ih =>
    change action A (fun j => add (addRows b (fun t => mul (c t) (s t j)))
      (mul (c b) (s b j))) i =
      add (addRows b (fun t => mul (c t) (action A (s t) i)))
        (mul (c b) (action A (s b) i))
    rw [action_add, ih, action_mul]

end Cryptix.CertiAkita.Poly
