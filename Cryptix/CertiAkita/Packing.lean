import Cryptix.CertiAkita.Basic

/-!
# Direct coefficient packing in the base field

The low coefficient bits are contracted with the position bits. The
retained coefficient index stays explicit until the scalar claim.
-/

namespace Cryptix.CertiAkita.Packing

variable {q : Nat} [NeZero q]

def collapse : List (Fin q) → (Nat → Fin q) → Nat → Fin q
  | [], f => f
  | r :: rs, f => collapse rs (bindBit r f)

theorem mle_append (xs ys : List (Fin q)) (f : Nat → Fin q) :
    mle (xs ++ ys) f = mle ys (collapse xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (bindBit x f)

theorem collapse_append (xs ys : List (Fin q)) (f : Nat → Fin q) :
    collapse (xs ++ ys) f = collapse ys (collapse xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (bindBit x f)

theorem collapse_at (rs : List (Fin q)) (f : Nat → Fin q) (j : Nat) :
    collapse rs f j = mle rs (fun i => f (2^rs.length * j + i)) := by
  induction rs generalizing f with
  | nil => simp [collapse, mle]
  | cons r rs ih =>
    rw [collapse, ih, mle, List.length_cons, Nat.pow_succ']
    apply congrArg (mle rs)
    funext i
    simp only [bindBit, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem mle_lerp (rs : List (Fin q)) (r : Fin q) (x y : Nat → Fin q) :
    mle rs (fun i => lerp r (x i) (y i)) = lerp r (mle rs x) (mle rs y) := by
  induction rs generalizing x y with
  | nil => rfl
  | cons s ss ih =>
    simp only [mle]
    rw [← ih]
    apply congrArg (mle ss)
    funext i
    simp only [bindBit, lerp]
    grind only

theorem mle_swap (xs ys : List (Fin q)) (f : Nat → Nat → Fin q) :
    mle xs (fun i => mle ys (f i)) = mle ys (fun j => mle xs (fun i => f i j)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons s ss ih =>
    refine Eq.trans ?_ (ih (fun i j => lerp s (f (2*i) j) (f (2*i+1) j)))
    rw [mle]
    apply congrArg (mle ss)
    funext i
    exact (mle_lerp ys s (f (2*i)) (f (2*i+1))).symm

/-- The coefficient of Y^k in block b, retaining the high coefficient
bits and contracting all position and low coefficient coordinates (57). -/
def partialAt (pack pos : List (Fin q)) (retained : Nat) (f : Nat → Fin q)
    (b k : Nat) : Fin q :=
  mle pos (fun j => collapse pack f (retained * (2^pos.length * b + j) + k))

/-- Evaluating the retained axis and the block axis recovers the original
opening (59), for every full grid and every point. -/
theorem scalar (pack tail pos blocks : List (Fin q)) (f : Nat → Fin q) :
    mle (pack ++ tail ++ pos ++ blocks) f =
      mle blocks (fun b => mle tail (partialAt pack pos (2^tail.length) f b)) := by
  rw [List.append_assoc, List.append_assoc, mle_append, ← List.append_assoc,
    mle_append]
  apply congrArg (mle blocks)
  funext b
  rw [collapse_append, collapse_at pos]
  simp only [collapse_at tail]
  exact mle_swap pos tail
    (fun j k => collapse pack f (2^tail.length * (2^pos.length * b + j) + k))

end Cryptix.CertiAkita.Packing
