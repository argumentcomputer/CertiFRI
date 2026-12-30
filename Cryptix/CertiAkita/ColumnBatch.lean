import Cryptix.CertiAkita.Packing

/-!
# Reducing column evaluations at a common row point to one opening

The row bits are low. Both the table and the ordered column targets are
fixed before drawing the column coordinates. The finite counting argument
models independent uniform draws. It assumes no zero divisors. A Fiat–Shamir
proof still needs to justify the order, distribution and commitment binding.
-/

namespace Cryptix.CertiAkita.ColumnBatch

variable {q : Nat} [NeZero q]

/-- The column targets determined by the original contiguous table. -/
def targets (z : List (Fin q)) (table : Nat → Fin q) (j : Nat) : Fin q :=
  mle z (fun i => table (2^z.length * j + i))

/-- The verifier needs only the target vector and column challenge. -/
def expected (s : List (Fin q)) (v : Nat → Fin q) : Fin q := mle s v

/-- Only live targets are transmitted. Derive the remaining slots locally. -/
def padded {w : Nat} (v : Vector (Fin q) w) (j : Nat) : Fin q :=
  if h : j < w then v.get ⟨j,h⟩ else 0

theorem packed (z s : List (Fin q)) (table : Nat → Fin q) :
    mle (z ++ s) table = expected s (targets z table) := by
  rw [Packing.mle_append]
  exact congrArg (mle s) (funext (Packing.collapse_at z table))

/-- Proof-side enumeration, one branch per possible coordinate. -/
def draws (q : Nat) : Nat → List (List (Fin q))
  | 0 => [[]]
  | n+1 => (List.finRange q).flatMap fun r => (draws q n).map (r :: ·)

theorem draws_length (q n : Nat) : (draws q n).length = q^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (xs : List (Fin q)) :
        (xs.flatMap (fun r => (draws q n).map (r :: ·))).length = xs.length * q^n := by
      induction xs with
      | nil => simp
      | cons x xs hi =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ih, hi,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [draws, h, List.length_finRange, Nat.pow_succ']

omit [NeZero q] in
/-- Each possible point occurs exactly once. -/
theorem draws_count (s : List (Fin q)) : (draws q s.length).count s = 1 := by
  induction s with
  | nil => simp [draws]
  | cons x xs ih =>
    have h (rs : List (Fin q)) :
        (rs.flatMap (fun r => (draws q xs.length).map (r :: ·))).count (x :: xs) =
          rs.count x := by
      induction rs with
      | nil => simp
      | cons r rs hr =>
        rw [List.flatMap_cons, List.count_append, hr, List.count_cons, Nat.add_comm]
        apply congrArg (Nat.add (rs.count x))
        rw [List.count_eq_countP, List.countP_map]
        by_cases he : r = x
        · subst r
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [← ih, List.count_eq_countP]
          apply List.countP_congr
          simp
        · rw [ite_eq_right (by simpa using he), List.countP_eq_zero]
          simp [he]
    rw [List.length_cons, draws, h, (List.nodup_finRange q).count,
      ite_eq_left (List.mem_finRange x)]

private theorem sum_bound {α : Type} (c a : Nat) (f : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, c * f x ≤ a) : c * (xs.map f).sum ≤ xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.mul_add, Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (by simp [hy]))) (h x (by simp))

/-- At most one branch needs the full bound b instead of the inductive bound a. -/
private theorem one_exception {α : Type} (c a b : Nat) (f : α → Nat) (bad : α → Prop)
    (unique : ∀ x y, bad x → bad y → x = y)
    (all : ∀ x, c * f x ≤ b) (good : ∀ x, ¬bad x → c * f x ≤ a)
    (xs : List α) (nd : xs.Nodup) : c * (xs.map f).sum ≤ xs.length * a + b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx, ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.mul_add]
    by_cases h : bad x
    · have bound := sum_bound c a f xs (fun y hy =>
        good y (fun hb => hx ((unique y x hb h) ▸ hy)))
      have := all x
      omega
    · have := good x h
      have := ih ht
      omega

private theorem unique_coordinate (field : ∀ a b : Fin q, a*b = 0 → a = 0 ∨ b = 0)
    {a b c d : Fin q} (diff : a ≠ c ∨ b ≠ d) (r s : Fin q)
    (hr : lerp r a b = lerp r c d) (hs : lerp s a b = lerp s c d) : r = s := by
  unfold lerp at hr hs
  have hzero : (r - s) * (b - a - (d - c)) = 0 := by grind only
  rcases field _ _ hzero with he | he
  · grind only
  · have ha : a = c := by
      have : r * (b - a - (d - c)) = 0 := by rw [he]; grind only
      grind only
    grind only

private def hits (n : Nat) (f g : Nat → Fin q) : Nat :=
  (draws q n).countP (fun s => mle s f == mle s g)

private theorem hits_bound (field : ∀ a b : Fin q, a*b = 0 → a = 0 ∨ b = 0)
    (n : Nat) (f g : Nat → Fin q) (i : Nat) (hi : i < 2^n) (hne : f i ≠ g i) :
    q * hits n f g ≤ n * q^n := by
  induction n generalizing f g i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp [hits, draws, mle, hne]
  | succ n ih =>
    let j := i / 2
    rw [Nat.pow_succ] at hi
    have hj : j < 2^n := by unfold j; omega
    have diff : f (2*j) ≠ g (2*j) ∨ f (2*j+1) ≠ g (2*j+1) := by
      rcases show i = 2*j ∨ i = 2*j+1 by unfold j; omega with h | h
      · exact Or.inl (h ▸ hne)
      · exact Or.inr (h ▸ hne)
    let bad := fun r => bindBit r f j = bindBit r g j
    let count := fun r => hits n (bindBit r f) (bindBit r g)
    have full (r : Fin q) : q * count r ≤ q * q^n := by
      apply Nat.mul_le_mul_left
      exact Nat.le_trans List.countP_le_length (Nat.le_of_eq (draws_length q n))
    have bound := one_exception q (n * q^n) (q * q^n) count bad
      (unique_coordinate field diff) full (fun r h => ih _ _ j hj h)
      _ (List.nodup_finRange q)
    rw [List.length_finRange] at bound
    rw [Nat.succ_mul, Nat.pow_succ', Nat.mul_left_comm n]
    simpa only [count, hits, draws, List.countP_flatMap, Function.comp_def, List.countP_map,
      mle] using bound

/-- For fixed targets with even one wrong column, the equality needed
by a truthful opening holds for at most n/q of the uniform column points.
This statement includes all padded columns in the table. -/
theorem false_target_bound (field : ∀ a b : Fin q, a*b = 0 → a = 0 ∨ b = 0)
    (z : List (Fin q)) (n : Nat) (table v : Nat → Fin q)
    (j : Nat) (hj : j < 2^n) (hne : targets z table j ≠ v j) :
    q * (draws q n).countP (fun s => mle (z ++ s) table == expected s v) ≤
      n * (draws q n).length := by
  simp only [packed, draws_length]
  exact hits_bound field n _ _ j hj hne

/-- For the reference AIR, the five low column bits address 20 live
columns. The next even catalog arity can add a sixth column bit. -/
theorem twenty_columns (field : ∀ a b : Fin q, a*b = 0 → a = 0 ∨ b = 0)
    (z : List (Fin q)) (table : Nat → Fin q) (v : Vector (Fin q) 20)
    (j : Fin 20) (hne : targets z table j.val ≠ v.get j) :
    q * (draws q 6).countP (fun s => mle (z ++ s) table == expected s (padded v)) ≤
      6 * q^6 := by
  rw [← draws_length]
  apply false_target_bound field z 6 table (padded v) j.val (by omega)
  simpa only [padded, j.isLt, ↓reduceDIte] using hne

end Cryptix.CertiAkita.ColumnBatch
