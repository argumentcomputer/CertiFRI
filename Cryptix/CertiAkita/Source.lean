import Cryptix.CertiAkita.Matrix

/-!
# Source blocks and opening claims

In this profile the two lowest table bits select a coefficient and a
position. Each block contains four field elements. The commitment stores
the base-four digits of each position consecutively. The opening first
recomposes them, then interpolates the position bit in the ring and
contracts the coefficient bit with the packing weights.
-/

namespace Cryptix.CertiAkita

structure Point (q : Nat) where
  pack : Fin q
  pos : Fin q
  blocks : List (Fin q)
  deriving DecidableEq, Repr

namespace Source

variable {q : Nat} [NeZero q]

/-- The two consecutive runs of n inner digits for block i (§4.5). -/
def block (n : Nat) (f : Nat → Fin q) (i j : Nat) : R q :=
  if j < n then R.four n (R.pair f (2*i)) j
  else R.four n (R.pair f (2*i+1)) (j-n)

/-- Recompose the two positions, then interpolate to obtain one partial. -/
def project (n : Nat) (pos : Fin q) (x : Nat → R q) : R q :=
  R.scale (1-pos) (R.decode 4 n x) +
    R.scale pos (R.decode 4 n (fun j => x (j+n)))

/-- Scalar opening claim obtained from the block partials. -/
def eval (r : Point q) (e : Nat → R q) : Fin q :=
  mle r.blocks (fun i => R.trace r.pack (e i))

theorem project_block (n : Nat) (f : Nat → Fin q) (pos : Fin q) (i : Nat) (hn : q ≤ 4^n) :
    project n pos (block n f i) =
      R.scale (1-pos) (R.pair f (2*i)) + R.scale pos (R.pair f (2*i+1)) := by
  have h0 : R.decode 4 n (block n f i) = R.pair f (2*i) := by
    refine Eq.trans (R.decode_congr 4 n ?_) (R.decode_four n _ hn)
    intro j hj
    simp [block, hj]
  have h1 : R.decode 4 n (fun j => block n f i (j+n)) = R.pair f (2*i+1) := by
    refine Eq.trans (R.decode_congr 4 n ?_) (R.decode_four n _ hn)
    intro j _
    simp [block, show ¬ j+n < n by omega]
  rw [project, h0, h1]

/-- Reordering the two lowest interpolations preserves the original MLE. -/
theorem eval_eq (n : Nat) (f : Nat → Fin q) (r : Point q) (hn : q ≤ 4^n) :
    eval r (fun i => project n r.pos (block n f i)) = mle (r.pack :: r.pos :: r.blocks) f := by
  simp only [eval, mle]
  apply congrArg (mle r.blocks)
  funext i
  rw [project_block n f r.pos i hn]
  simp [R.trace, R.scale, R.pair, bindBit, lerp]
  grind

private theorem decode_zero (n : Nat) :
    R.decode (4 : Fin q) n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [R.decode_succ, ih]
    ext <;> simp [R.scale] <;> grind

private theorem decode_linear (n : Nat) (t : R q) (x y : Nat → R q) :
    R.decode 4 n (fun i => x i + t * y i) = R.decode 4 n x + t * R.decode 4 n y := by
  induction n generalizing x y with
  | zero =>
    apply R.ext <;> simp [R.decode, Gadget.decode] <;> grind
  | succ n ih =>
    simp only [R.decode_succ, ih]
    clear ih
    ext <;> simp [R.scale] <;> grind

/-- Projecting a folded response gives the same ring value as folding
the pre-challenge partials. All blocks use the same position coordinate. -/
theorem project_dot (n b : Nat) (pos : Fin q) (c : Nat → R q) (s : Nat → Nat → R q) :
    project n pos (fun j => R.dot b c (fun i => s i j)) =
      R.dot b c (fun i => project n pos (s i)) := by
  induction b with
  | zero =>
    simp only [R.dot, project, decode_zero]
    ext <;> simp [R.scale] <;> grind
  | succ b ih =>
    simp only [R.dot]
    rw [← ih]
    simp only [project, decode_linear]
    ext <;> simp [R.scale] <;> grind

end Source

end Cryptix.CertiAkita
