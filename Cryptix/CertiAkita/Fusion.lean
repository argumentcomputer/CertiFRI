import Cryptix.CertiAkita.Sumcheck

/-!
# Connecting Akita's two sum-checks

Equation (125) combines a linear relation on the successor witness with
the Stage 1 claim about its mapped table, plus a binary constraint on the
compression digits. We derive its Boolean sum from the linear relation
and the two digit predicates. Tables are zero-extended beyond the cube.
-/

namespace Cryptix.CertiAkita

variable {q : Nat} [NeZero q]

/-- Low-bit-first Boolean Lagrange weights, zero outside the cube. -/
def weight : List (Fin q) → Nat → Fin q
  | [], i => if i = 0 then 1 else 0
  | t :: ts, i => (if i % 2 = 0 then 1 - t else t) * weight ts (i / 2)

theorem mle_eq_sum (r : List (Fin q)) (f : Nat → Fin q) :
    mle r f = cubeSum r.length (fun i => weight r i * f i) := by
  induction r generalizing f with
  | nil => simp [mle, cubeSum, weight, Fin.one_mul]
  | cons t ts ih =>
    rw [mle, ih, List.length_cons, cubeSum]
    apply congrArg (cubeSum ts.length)
    funext i
    simp only [weight, bindBit, lerp, show (2*i+1) % 2 ≠ 0 by omega,
      show (2*i) % 2 = 0 by omega, show (2*i+1) / 2 = i by omega,
      show (2*i) / 2 = i by omega, ↓reduceIte]
    grind only

/-- A single column of the relation is obtained by applying it to this table. -/
def basis (i j : Nat) : Fin q := if j = i then 1 else 0

def Linear (l : (Nat → Fin q) → Fin q) : Prop :=
  ∀ (a : Fin q) (x y : Nat → Fin q), l (fun i => a * x i + y i) = a * l x + l y

theorem linear_mle (r : List (Fin q)) (f : Nat → (Nat → Fin q) → Fin q)
    (h : ∀ j, Linear (f j)) : Linear (fun w => mle r (fun i => f i w)) := by
  induction r generalizing f with
  | nil => exact h 0
  | cons t ts ih =>
    apply ih (fun i w => lerp t (f (2*i) w) (f (2*i+1) w))
    intro i a x y
    dsimp only [lerp]
    rw [h (2*i), h (2*i+1)]
    grind only

theorem linear_cubeSum (n : Nat) : Linear (cubeSum n : (Nat → Fin q) → Fin q) := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro a x y
    simp only [cubeSum]
    rw [← ih]
    apply congrArg (cubeSum n)
    funext i
    grind only

namespace Linear

variable {l : (Nat → Fin q) → Fin q}

theorem zero (hl : Linear l) : l (fun _ => 0) = 0 := by
  have h := hl 1 (fun _ => 0) (fun _ => 0)
  simp only [Fin.one_mul, Fin.add_zero] at h
  grind only

theorem scale (hl : Linear l) (a : Fin q) (x : Nat → Fin q) :
    l (fun i => a * x i) = a * l x := by
  simpa only [Fin.add_zero, hl.zero] using hl a x (fun _ => 0)

theorem add (hl : Linear l) (x y : Nat → Fin q) :
    l (fun i => x i + y i) = l x + l y := by
  simpa only [Fin.one_mul] using hl 1 x y

theorem map_cubeSum (hl : Linear l) (n : Nat) (g : Nat → Nat → Fin q) :
    cubeSum n (fun i => l (g i)) = l (fun j => cubeSum n (fun i => g i j)) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum, ← hl.add]
    exact ih (fun i j => g (2*i) j + g (2*i+1) j)

private theorem sum_basis (n : Nat) (w : Nat → Fin q) (j : Nat) :
    cubeSum n (fun i => w i * basis i j) = if j < 2^n then w j else 0 := by
  induction n generalizing w j with
  | zero =>
    by_cases hj : j = 0
    · simp [cubeSum, basis, hj, Fin.mul_one]
    · simp [cubeSum, basis, hj, show ¬ j < 1 by omega, Fin.mul_zero]
  | succ n ih =>
    have pair (i : Nat) :
        w (2*i) * basis (2*i) j + w (2*i+1) * basis (2*i+1) j =
        w j * basis i (j / 2) := by
      by_cases he : j = 2*i
      · simp [basis, he, show (2*i) / 2 = i by omega, Fin.mul_zero]
      by_cases ho : j = 2*i+1
      · simp [basis, ho, show (2*i+1) / 2 = i by omega, Fin.mul_zero]
      simp [basis, he, ho, show j / 2 ≠ i by omega, Fin.mul_zero]
    simp only [cubeSum, pair]
    rw [ih (fun _ => w j) (j / 2)]
    rw [Nat.pow_succ]
    split <;> split <;> first | rfl | omega

/-- Recover a relation on any supported witness from its public columns. -/
theorem expand (hl : Linear l) (n : Nat) (w : Nat → Fin q)
    (hw : ∀ i, 2^n ≤ i → w i = 0) :
    cubeSum n (fun i => w i * l (basis i)) = l w := by
  simp only [← hl.scale]
  rw [hl.map_cubeSum n (fun i j => w i * basis i j)]
  apply congrArg l
  funext j
  rw [sum_basis]
  split
  · rfl
  · exact (hw j (by omega)).symm

end Linear

/-- Outside the hypercube the public weights are zero. -/
theorem weight_past (rs : List (Fin q)) (i : Nat) (hi : 2^rs.length ≤ i) :
    weight rs i = 0 := by
  induction rs generalizing i with
  | nil => simp [weight, show i ≠ 0 by simp at hi; omega]
  | cons r rs ih =>
    simp only [List.length_cons, Nat.pow_succ] at hi
    rw [weight, ih _ (by omega), Fin.mul_zero]

/-- To evaluate a public row's MLE, run that linear row once on the
equality weights. This avoids scanning it once for every basis vector. -/
theorem Linear.eval_columns {l : (Nat → Fin q) → Fin q} (hl : Linear l) (rs : List (Fin q)) :
    mle rs (fun i => l (basis i)) = l (weight rs) := by
  rw [mle_eq_sum, hl.expand _ _ (weight_past rs)]

/-- Stage 1 starts with target zero when every mapped digit is a root of
the range polynomial (79) for base four. -/
theorem range_zero (tau : List (Fin q)) (w : Nat → Fin q)
    (h : ∀ i, mapped (w i) * (mapped (w i) - 2) = 0) :
    mle tau (fun i => mapped (w i) * (mapped (w i) - 2)) = 0 := by
  rw [funext h]
  exact (linear_mle tau (fun i x => x i) (fun _ _ _ _ => rfl)).zero

/-- The restricted equality weights of Remark 6.2 share the range point. -/
def fusedWeight (rs : List (Fin q)) (binary : Nat → Bool) (γ ζ : Fin q) (i : Nat) : Fin q :=
  (γ + if binary i then ζ else 0) * weight rs i

theorem fused_target (rs : List (Fin q)) (w : Nat → Fin q)
    (l : (Nat → Fin q) → Fin q) (binary : Nat → Bool) (γ ζ : Fin q)
    (hl : Linear l) (hw : ∀ i, 2^rs.length ≤ i → w i = 0)
    (hb : ∀ i, binary i = true → mapped (w i) = 0) :
    cubeSum rs.length (fun i => w i * l (basis i) + fusedWeight rs binary γ ζ i * mapped (w i)) =
    l w + γ * mle rs (fun i => mapped (w i)) := by
  rw [← hl.expand rs.length w hw, mle_eq_sum,
    ← (linear_cubeSum rs.length).scale, ← (linear_cubeSum rs.length).add]
  apply congrArg (cubeSum rs.length)
  funext i
  unfold fusedWeight
  split
  · rw [hb i (by assumption)]
    grind only
  · grind only

end Cryptix.CertiAkita
