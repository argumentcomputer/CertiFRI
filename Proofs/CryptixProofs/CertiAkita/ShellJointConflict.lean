import CryptixProofs.CertiAkita.ShellJointDigits

/-!
# Cross-transcript consistency and an additional opening

The two transcripts can use different oracle windows and different
response height limits. Only the public matrix, image vector and
digit conventions are shared. A discrepancy in a recovered source
has a concrete signed certificate involving the two recovered blocks.
The last theorem tests any additional bounded reply at these images.
-/

namespace Cryptix.CertiAkita.Shallow.ShellJoint

open Fp128 Fp128.UnitShell
open Fp128.UnitShell.Recover (Digests Columns)

variable {u : Profile} {h m b r radius depth ht ht' : ℕ}
  {A : RingMatrix q (h*u.d) r (depth*b)} {images : Grid u h m r}
  {ds es : Digests m} {t t' : Transcript u h m (depth*b)}

attribute [local irreducible] Bind.encode Bind.decode Bind.recoded Bind.validate
  Recover.image Recover.publicImages Recover.fold Recover.check

private theorem digits (pos : 0 < radius) (good : canonical radius depth (blocks t) = true)
    (i : Fin m) : Bind.Digits radius ((blocks t).get i) :=
  Bind.recoded_digits pos (of_decide_eq_true good i)

/-- A mismatch of recovered canonical blocks yields the signed
difference at its own index, with the sharp balanced-digit bound. -/
theorem cross (pos : 0 < radius) (room : 2*radius < q)
    (ok : Checked A images ds ht t) (ok' : Checked A images es ht' t')
    (good : canonical radius depth (blocks t) = true)
    (good' : canonical radius depth (blocks t') = true)
    (i : Fin m) (ne : (blocks t).get i ≠ (blocks t').get i) :
    Bind.validate A (2*radius-1)
      (Bind.difference ((blocks t).get i) ((blocks t').get i)) = true := by
  have left := (Recover.verified (ok.verified i)).2.2.2.2.2
  have right := (Recover.verified (ok'.verified i)).2.2.2.2.2
  exact (Bind.validate_iff ..).mpr (Bind.of_images ne (left.trans right.symm)
    (Bind.short_digits room (digits pos good i) (digits pos good' i)))

theorem agree_or_validate (pos : 0 < radius) (room : 2*radius < q)
    (cover : q ≤ (2*radius)^depth) {x y : Grid u h m b}
    (first : recover? radius depth A images ds ht t = some x)
    (second : recover? radius depth A images es ht' t' = some y) :
    x = y ∨ ∃ i, Bind.validate A (2*radius-1)
      (Bind.difference ((blocks t).get i) ((blocks t').get i)) = true := by
  obtain ⟨ok,openX⟩ := (recover_iff pos cover).mp first
  obtain ⟨ok',openY⟩ := (recover_iff pos cover).mp second
  have hx := ok.forced openX.2
  have hy := ok'.forced openY.2
  by_cases eq : blocks t = blocks t'
  · left
    have same := congrArg (decode radius depth) (hx.symm.trans (eq.trans hy))
    simpa only [decode_encode radius depth pos cover] using same
  · have atI : ∃ i, (blocks t).get i ≠ (blocks t').get i := by
      by_contra! same
      exact eq (Vector.ext (fun j hj => same ⟨j,hj⟩))
    obtain ⟨i,ne⟩ := atI
    have good : canonical radius depth (blocks t) = true := by
      rw [canonical_iff,hx,decode_encode radius depth pos cover]
    have good' : canonical radius depth (blocks t') = true := by
      rw [canonical_iff,hy,decode_encode radius depth pos cover]
    exact Or.inr ⟨i,cross pos room ok ok' good good' i ne⟩

/-- Test a new checked reply at the original window, or at any other
window for the same public images. -/
theorem extend (pos : 0 < radius) (room : 2*radius < q)
    (ok : Checked A images ds ht t) (good : canonical radius depth (blocks t) = true)
    {z : Columns u h (depth*b)} (valid : Bind.boundedCheck u h ht' A images es z = true) :
    z = Recover.fold u h es (blocks t) ∨
      Bind.validate A (ht' + Bind.foldHeight u m radius)
        (Bind.difference z (Recover.fold u h es (blocks t))) = true := by
  by_cases eq : z = Recover.fold u h es (blocks t)
  · exact Or.inl eq
  have pred := Bind.honest_bounded ok.positive room (digits pos good) A es
  rw [ok.opens] at pred
  rw [Bind.boundedCheck,Bool.and_eq_true,Bind.fits_iff,Recover.check,beq_iff_eq] at valid pred
  exact Or.inr ((Bind.validate_iff ..).mpr (Bind.of_images eq (valid.2.trans pred.2.symm)
    (Bind.short_height valid.1 pred.1)))

end Cryptix.CertiAkita.Shallow.ShellJoint
