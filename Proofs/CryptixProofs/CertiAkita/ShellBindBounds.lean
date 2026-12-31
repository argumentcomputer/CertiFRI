import CryptixProofs.CertiAkita.ShellBind

/-!
# Two different coefficient bounds

Responses use closed centered intervals, so two replies of height L
produce a difference of height at most 2L. An individual radix-2m
digit is in the half-open interval from −m to m, so two digit vectors
give the sharper bound 2m−1. Recoding implies this range check.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Bind

open OuterAir.Paired.Pinned
open QuadraticResponse (Within)

variable {d n b m r : ℕ}

def Height (height : ℕ) (x : Packed d n) :=
  ∀ j k, Within height (Recover.read x j k)

def Digits (radius : ℕ) (x : Packed d n) :=
  CommitBinding.Bounded radius (Recover.read x)

theorem fits_iff (height : ℕ) (x : Packed d n) : fits height x = true ↔ Height height x := by
  simp only [fits,Vector.all_eq_true,decide_eq_true_eq,Height,Fin.forall_iff,Within]
  rfl

theorem signed_bound {height : ℕ} {a : F} (small : Within height a) :
    -(height : ℤ) ≤ MatrixWitness.signed a ∧ MatrixWitness.signed a ≤ height := by
  unfold Within at small
  unfold MatrixWitness.signed
  have h := a.isLt
  split <;> omega

theorem short_height {a b : ℕ} {x y : Packed d n} (hx : Height a x) (hy : Height b y) :
    Short (a+b) (difference x y) := by
  intro j k
  rw [difference_at]
  have u := signed_bound (hx j k)
  have v := signed_bound (hy j k)
  omega

theorem short_digits {radius : ℕ} (room : 2*radius < q) {x y : Packed d n}
    (hx : Digits radius x) (hy : Digits radius y) :
    Short (2*radius-1) (difference x y) := by
  intro j k
  rw [difference_at]
  have u := MatrixWitness.digit_bound room _ (hx j k)
  have v := MatrixWitness.digit_bound room _ (hy j k)
  omega

theorem digits_height {radius : ℕ} (room : 2*radius < q) {x : Packed d n}
    (hx : Digits radius x) : Height radius x := by
  intro j k
  have bound := MatrixWitness.digit_bound room _ (hx j k)
  unfold MatrixWitness.signed at bound
  unfold Within
  split at bound <;> omega

theorem encoded_digits {radius : ℕ} (positive : 0 < radius)
    (depth : ℕ) (x : Packed d b) : Digits radius (encode radius depth x) := by
  intro j k
  rw [encoded_at]
  exact Gadget.balanced_mem _ _ _ _ positive

theorem recoded_digits {radius depth : ℕ} (positive : 0 < radius)
    {x : Packed d (depth*b)} (good : recoded radius depth x = true) : Digits radius x := by
  rw [recoded,beq_iff_eq] at good
  exact good ▸ encoded_digits positive depth (decode radius depth x)

theorem boundedCheck_iff {p : Profile} {h : ℕ} (height : ℕ)
    (A : RingMatrix q (h*p.d) r n) (images : Vector (Packed (h*p.d) r) m)
    (ds : Recover.Digests m) (z : Packed (h*p.d) n) :
    boundedCheck p h height A images ds z = true ↔
      Height height z ∧ Recover.Equations p h A images ds z := by
  rw [boundedCheck,Bool.and_eq_true,fits_iff,Recover.check_iff]

end Cryptix.CertiAkita.Fp128.UnitShell.Bind
