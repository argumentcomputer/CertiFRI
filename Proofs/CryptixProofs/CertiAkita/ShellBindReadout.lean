import CryptixProofs.CertiAkita.ShellBindBounds

/-!
# Two retained answers to a common challenge

The public block images and matrix are fixed. The unused digest bits
may change because the folded row sees only sampled slots. Distinct
height-checked replies yield a concrete integer witness under that same
matrix. For the raw modular checker a failed height test remains a
separate alternative. These are deterministic implications and do not
bound a quantum response measurement.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Bind

variable {p : Profile} {h m n r height : ℕ}
  {A : RingMatrix q (h*p.d) r n} {images : Vector (Packed (h*p.d) r) m}
  {ds es : Recover.Digests m} {z w : Packed (h*p.d) n}

theorem same_image (same : ∀ i, slot p (ds.get i) = slot p (es.get i))
    (hz : Recover.check p h A images ds z = true)
    (hw : Recover.check p h A images es w = true) :
    Recover.image A z = Recover.image A w := by
  have eq : Recover.challenges p h ds = Recover.challenges p h es := by
    apply Recover.read_injective
    funext j
    rw [Recover.read_challenge,Recover.read_challenge,draw,draw,same]
  rw [Recover.check,beq_iff_eq] at hz hw
  rw [hz,hw,Recover.fold,Recover.fold,eq]

theorem same_slots (same : ∀ i, slot p (ds.get i) = slot p (es.get i))
    (hz : boundedCheck p h height A images ds z = true)
    (hw : boundedCheck p h height A images es w = true) :
    z = w ∨ Relation A (2*height) (difference z w) := by
  rw [boundedCheck,Bool.and_eq_true,fits_iff] at hz hw
  by_cases eq : z = w
  · exact .inl eq
  · rw [two_mul]
    exact .inr (of_images eq (same_image same hz.2 hw.2) (short_height hz.1 hw.1))

theorem same_challenge (hz : boundedCheck p h height A images ds z = true)
    (hw : boundedCheck p h height A images ds w = true) :
    z = w ∨ Relation A (2*height) (difference z w) :=
  same_slots (fun _ => rfl) hz hw

theorem nonunique (hz : boundedCheck p h height A images ds z = true)
    (hw : boundedCheck p h height A images ds w = true) (ne : z ≠ w) :
    validate A (2*height) (difference z w) = true :=
  (validate_iff ..).mpr ((same_challenge hz hw).resolve_left ne)

theorem raw_alternative (height : ℕ) (hz : Recover.check p h A images ds z = true)
    (hw : Recover.check p h A images ds w = true) :
    z = w ∨ validate A (2*height) (difference z w) = true ∨
      fits height z = false ∨ fits height w = false := by
  by_cases ne : z = w
  · exact .inl ne
  by_cases sz : fits height z = true
  · by_cases sw : fits height w = true
    · exact .inr (.inl (nonunique (p := p) (h := h) (A := A) (images := images) (ds := ds)
        (Bool.and_eq_true_iff.mpr ⟨sz,hz⟩) (Bool.and_eq_true_iff.mpr ⟨sw,hw⟩) ne))
    · exact .inr (.inr (.inr (Bool.eq_false_iff.mpr sw)))
  · exact .inr (.inr (.inl (Bool.eq_false_iff.mpr sz)))

end Cryptix.CertiAkita.Fp128.UnitShell.Bind
