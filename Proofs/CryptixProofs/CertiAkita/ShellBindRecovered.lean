import CryptixProofs.CertiAkita.ShellBindReadout

/-!
# Binding a recovered block to a supplied digit image

The supplied vector must really open the selected public image. The
extractor must really return the second vector. Under just a digit
range check this gives equality, a bounded matrix witness, or an
out-of-range coefficient. With explicit balanced recoding the source
itself is recovered on the equality branch.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Bind

variable {p : Profile} {h m n r radius depth b : ℕ}
  {ds es : Recover.Digests m} {i : Fin m}
  {images : Vector (Packed (h*p.d) r) m}

section General
variable {A : RingMatrix q (h*p.d) r n} {z w y x : Packed (h*p.d) n}

theorem recovered (room : 2*radius < q)
    (hit : Recover.extract? p h A images i ds es z w = some y)
    (supplied : Recover.image A x = images.get i) (small : Digits radius x) :
    y = x ∨ Relation A (2*radius-1) (difference y x) ∨ ¬Digits radius y := by
  by_cases ne : y = x
  · exact .inl ne
  by_cases valid : Digits radius y
  · have eq := (Recover.verified hit).2.2.2.2.2
    exact .inr (.inl (of_images ne (eq.trans supplied.symm) (short_digits room valid small)))
  · exact .inr (.inr valid)

theorem recovered_height (height : ℕ) (room : 2*radius < q)
    (hit : Recover.extract? p h A images i ds es z w = some y)
    (supplied : Recover.image A x = images.get i) (small : Digits radius x) :
    y = x ∨ validate A (height+radius) (difference y x) = true ∨ fits height y = false := by
  by_cases ne : y = x
  · exact .inl ne
  by_cases valid : fits height y = true
  · have eq := (Recover.verified hit).2.2.2.2.2
    exact .inr (.inl ((validate_iff ..).mpr (of_images ne (eq.trans supplied.symm)
      (short_height ((fits_iff ..).mp valid) (digits_height room small)))))
  · exact .inr (.inr (Bool.eq_false_iff.mpr valid))

end General

variable {A : RingMatrix q (h*p.d) r (depth*b)}
  {z w y : Packed (h*p.d) (depth*b)} {source : Packed (h*p.d) b}

theorem canonical (positive : 0 < radius) (room : 2*radius < q)
    (cover : q ≤ (2*radius)^depth)
    (hit : Recover.extract? p h A images i ds es z w = some y)
    (supplied : Recover.image A (encode radius depth source) = images.get i) :
    recoded radius depth y = false ∨
    (y = encode radius depth source ∧ decode radius depth y = source) ∨
    (y ≠ encode radius depth source ∧ recoded radius depth y = true ∧
      Relation A (2*radius-1) (difference y (encode radius depth source)) ∧
      validate A (2*radius-1) (difference y (encode radius depth source)) = true) := by
  by_cases good : recoded radius depth y = true
  · by_cases ne : y = encode radius depth source
    · exact .inr (.inl ⟨ne,by rw [ne,decode_encode positive cover]⟩)
    have alt := recovered room hit supplied (encoded_digits positive depth source)
    have rel := (alt.resolve_left ne).resolve_right (not_not.mpr (recoded_digits positive good))
    exact .inr (.inr ⟨ne,good,rel,(validate_iff ..).mpr rel⟩)
  · exact .inl (Bool.eq_false_iff.mpr good)

theorem checked_recovery (positive : 0 < radius) (room : 2*radius < q)
    (cover : q ≤ (2*radius)^depth)
    (hit : Recover.extract? p h A images i ds es z w = some y)
    (supplied : Recover.image A (encode radius depth source) = images.get i)
    (valid : recoded radius depth y = true) (ne : decode radius depth y ≠ source) :
    validate A (2*radius-1) (difference y (encode radius depth source)) = true := by
  rcases canonical positive room cover hit supplied with bad|same|witness
  · cases valid.symm.trans bad
  · exact False.elim (ne same.2)
  · exact witness.2.2.2

end Cryptix.CertiAkita.Fp128.UnitShell.Bind
