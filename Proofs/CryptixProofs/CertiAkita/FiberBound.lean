import CryptixProofs.CertiFRI.Qrom.CompressedOracle

/-!
# Squared transition bound for one compressed-oracle fiber

The decompression map swaps the blank register and the uniform
superposition of populated entries. The squared norms of the blank
components before and after decompression therefore share one budget.
Keeping this pair together on each side of the query gives a factor
of eight in the probability bound.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Qrom

variable {W Y : Type*}

private def blank (f : QState (W × Option Y)) : QState W := fun w => f (w, none)

private theorem sq_add [Fintype W] (f g : QState W) :
    sqNorm (f + g) ≤ 2 * (sqNorm f + sqNorm g) := by
  have h := pow_le_pow_left₀ (normQ_nonneg _) (normQ_add_le f g) 2
  rw [normQ_sq] at h
  rw [← normQ_sq f, ← normQ_sq g]
  nlinarith [sq_nonneg (normQ f - normQ g)]

variable [Fintype W] [Fintype Y]

private theorem split_norm (f : QState (W × Option Y)) :
    sqNorm f = sqNorm (blank f) + ∑ u : Y, sqNorm (fun w => f (w, some u)) := by
  simp only [sqNorm, Fintype.sum_prod_type_right, Fintype.sum_option, blank]

private theorem blank_le (f : QState (W × Option Y)) : sqNorm (blank f) ≤ sqNorm f := by
  rw [split_norm f]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sqNorm_nonneg _)

/-- Every populated register receives the same additive displacement. -/
private def shift (f : QState (W × Option Y)) : QState W :=
  (((1 / Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) • (blank f - blank (decompFiber f))

omit [Fintype W] in
private theorem shift_eq (f : QState (W × Option Y)) (w : W) (u : Y) :
    decompFiber f (w, some u) = f (w, some u) + shift f w := by
  let N := (Fintype.card Y : ℝ)
  have sq : (((1 / Real.sqrt N) : ℝ) : ℂ) * (((1 / Real.sqrt N) : ℝ) : ℂ) =
      (((1 / N) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [shift, blank, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, decompFiber, decomp1]
  rw [mul_sub, ← mul_assoc, sq]
  ring

variable [Nonempty Y]

/-- The blank output depends only on the populated part of the input.
Remove the blank input before applying norm preservation. -/
private theorem blank_pair (f : QState (W × Option Y)) :
    sqNorm (blank f) + sqNorm (blank (decompFiber f)) ≤ sqNorm f := by
  let g : QState (W × Option Y) := fun p => match p.2 with
    | none => 0
    | some u => f (p.1, some u)
  have same : blank (decompFiber f) = blank (decompFiber g) := rfl
  rw [same]
  refine (add_le_add le_rfl (blank_le _)).trans_eq ?_
  rw [isUnitary_decompFiber.preserve_sqNorm, split_norm f, split_norm g,
    show blank g = 0 from rfl, sqNorm_zero, zero_add]

private theorem shift_sq (f : QState (W × Option Y)) :
    sqNorm (shift f) ≤ 2 / (Fintype.card Y : ℝ) * sqNorm f := by
  have hp : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have bound := sq_add (blank f) (-blank (decompFiber f))
  rw [sqNorm_neg] at bound
  have paired := bound.trans (mul_le_mul_of_nonneg_left (blank_pair f) (by norm_num))
  rw [shift, sqNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hp)), div_pow,
    one_pow, Real.sq_sqrt hp.le, sub_eq_add_neg]
  exact (mul_le_mul_of_nonneg_left paired (by positivity)).trans_eq (by ring)

omit [Nonempty Y] in
private theorem project_sum (B : Y → Prop) [DecidablePred B] (g : QState (W × Option Y)) :
    sqNorm (proj (fiberBad B) g) =
      ∑ u ∈ Finset.univ.filter B, sqNorm (fun w => g (w, some u)) := by
  have zero : blank (proj (fiberBad B) g) = 0 := by
    funext w
    simp [blank, proj, fiberBad]
  rw [split_norm, zero, sqNorm_zero, zero_add, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : B u <;> simp [proj, fiberBad, hu, sqNorm]

/-- A query starting with zero amplitude on all marked answers places
at most eight times their fraction of the input squared norm there. -/
theorem fiber_sq {Vx : Y → QState W → QState W}
    (hVx : ∀ u : Y, IsUnitary (Vx u))
    {B : Y → Prop} [DecidablePred B] {ε : ℝ}
    (hB : Cryptix.CertiFRI.Oracle.FractionLE B ε)
    (f : QState (W × Option Y))
    (hf : ∀ w u, B u → f (w, some u) = 0) :
    sqNorm (proj (fiberBad B) (compressedOracleFiber Vx f)) ≤ 8 * ε * sqNorm f := by
  let N := (Fintype.card Y : ℝ)
  have hp : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let h := stdOracleFiber Vx (decompFiber f)
  have norm_h : sqNorm h = sqNorm f :=
    ((isUnitary_stdOracleFiber hVx).preserve_sqNorm _).trans
      (isUnitary_decompFiber.preserve_sqNorm f)
  have each (u : Y) (hu : B u) :
      sqNorm (fun w => compressedOracleFiber Vx f (w, some u)) ≤ 8 / N * sqNorm f := by
    have input : (fun w => decompFiber f (w, some u)) = shift f := by
      funext w
      rw [shift_eq, hf w u hu, zero_add]
    have output : (fun w => compressedOracleFiber Vx f (w, some u)) =
        Vx u (shift f) + shift h := by
      funext w
      change decompFiber h (w, some u) = _
      rw [shift_eq]
      simp only [h, stdOracleFiber, input, Pi.add_apply]
    rw [output]
    refine (sq_add _ _).trans ?_
    rw [(hVx u).preserve_sqNorm]
    have post := shift_sq h
    rw [norm_h] at post
    refine (mul_le_mul_of_nonneg_left (add_le_add (shift_sq f) post) (by norm_num)).trans_eq ?_
    dsimp only [N]
    ring
  rw [project_sum]
  refine (Finset.sum_le_sum (fun u hu => each u (Finset.mem_filter.mp hu).2)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hB.card_filter_le
    (mul_nonneg (by positivity) (sqNorm_nonneg f))).trans_eq ?_
  change ε * N * (8 / N * sqNorm f) = _
  field_simp

end Cryptix.CertiAkita.Qrom
