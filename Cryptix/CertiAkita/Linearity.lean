import Cryptix.CertiAkita.Fold
import Cryptix.CertiAkita.Fusion

/-!
# Linearity of the public relation

The verifier reads witness digits directly at fixed offsets. All subsequent
recompositions, matrix scans, quotient corrections and interpolations are
linear in those digits. This justifies evaluating the batched relation on
the basis tables to obtain the public weights in (125).
-/

namespace Cryptix.CertiAkita.Params

variable {q : Nat} [NeZero q] (p : Params q)

private theorem decode_mix (b : Fin q) (n : Nat) (a : Fin q) (x y : Nat → R q) :
    R.decode b n (fun i => R.scale a (x i) + y i) =
      R.scale a (R.decode b n x) + R.decode b n y := by
  induction n generalizing x y with
  | zero => ext <;> simp [R.decode, Gadget.decode, R.scale, Fin.mul_zero]
  | succ n ih =>
    simp only [R.decode_succ, ih]
    ext <;> simp [R.scale] <;> grind only

omit [NeZero q] in
private theorem get_mix (l : Layout) (a : Fin q) (x y : Nat → Fin q) (j : Nat) :
    l.get (fun i => a * x i + y i) j =
      fun k => R.scale a (l.get x j k) + l.get y j k := rfl

private theorem readFour_mix (a : Fin q) (x y : Nat → Fin q) :
    p.readFour (fun i => a * x i + y i) =
      fun j => R.scale a (p.readFour x j) + p.readFour y j := by
  funext j
  simp only [readFour, get_mix, decode_mix]

private theorem readBits_mix (a : Fin q) (x y : Nat → Fin q) (j : Nat) :
    p.readBits (fun i => a * x i + y i) j =
      R.scale a (p.readBits x j) + p.readBits y j := by
  simp only [readBits, get_mix, decode_mix]

private theorem project_mix (n : Nat) (pos a : Fin q) (x y : Nat → R q) :
    Source.project n pos (fun i => R.scale a (x i) + y i) =
      R.scale a (Source.project n pos x) + Source.project n pos y := by
  simp only [Source.project, decode_mix]
  ext <;> simp [R.scale] <;> grind only

private theorem eval_mix (α a : Fin q) (x y : R q) :
    R.eval α (R.scale a x + y) = a * R.eval α x + R.eval α y := by
  simp [R.eval, R.scale]
  grind only

private theorem scan_mix (α : Fin q) (n : Nat) (s : Nat → R q) (a : Fin q) (x y : Nat → R q) :
    R.scan α n s (fun i => R.scale a (x i) + y i) =
      a * R.scan α n s x + R.scan α n s y := by
  induction n with
  | zero => simp [R.scan, Fin.mul_zero]
  | succ n ih =>
    simp only [R.scan, ih, eval_mix]
    grind only

private theorem scalar_mix (r : Point q) (a : Fin q) (x y : Nat → R q) :
    Source.eval r (fun i => R.scale a (x i) + y i) =
      a * Source.eval r x + Source.eval r y := by
  have hm : Linear (mle r.blocks) :=
    linear_mle r.blocks (fun j w => w j) (fun _ _ _ _ => rfl)
  unfold Source.eval
  rw [← hm]
  apply congrArg (mle r.blocks)
  funext i
  simp [R.trace, lerp, R.scale]
  grind only

private theorem lhs_mix (r : Point q) (c : Nat → R q) (α : Fin q) (i : Nat)
    (a : Fin q) (x y : Nat → Fin q) :
    p.lhs r c α (fun j => a * x j + y j) i = a * p.lhs r c α x i + p.lhs r c α y i := by
  unfold lhs
  split <;> simp only [readFour_mix, readBits_mix, get_mix, project_mix, scan_mix,
    eval_mix, scalar_mix, Fin.mul_zero, Fin.add_zero] <;> grind only

/-- Every coefficient of the nine public rows is independent of the
witness, including the coefficients of the quotient columns. -/
theorem batch_linear (r : Point q) (c : Nat → R q) (α : Fin q) (tau : List (Fin q)) :
    Linear (p.batch r c α tau) := by
  apply linear_mle tau (p.row r c α)
  intro i a x y
  unfold row
  split
  · rw [p.lhs_mix, p.readFour_mix, eval_mix]
    grind only
  · exact p.lhs_mix r c α i a x y

end Cryptix.CertiAkita.Params
