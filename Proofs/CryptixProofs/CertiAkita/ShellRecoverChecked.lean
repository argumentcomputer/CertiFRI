import CryptixProofs.CertiAkita.ShellRecoverQuotient

/-!
# Correctness of checked shell coordinate recovery

Two responses satisfying the same public image equations suffice.
There is no premise that the supplied block images came from a known
source. The final theorem separately establishes exact recovery when
the source columns and both responses are generated honestly.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Recover

variable {m n r : ℕ} {p : Profile} {h : ℕ} {i : Fin m} {ds es : Digests m}
  {A : RingMatrix q (h*p.d) r n} {images : Vector (Columns p h r) m}
  {z w y : Columns p h n}

theorem quotient_image (positive : 0 < h) (adj : neighbors p i ds es = true)
    (hz : Equations p h A images ds z) (hw : Equations p h A images es w) :
    Poly.action A (read (quotient p h (ds.get i) (es.get i) z w)) =
      read (images.get i) := by
  funext j
  rw [read_quotient,Poly.action_mul]
  unfold Coordinate.delta
  rw [Poly.action_mix,hz,hw]
  exact divide positive adj (fun l => read (images.get l) j)

theorem accepted (positive : 0 < h) (adj : neighbors p i ds es = true)
    (hz : Equations p h A images ds z) (hw : Equations p h A images es w) :
    ∃ y, block? p h i ds es z w = some y ∧
      extract? p h A images i ds es z w = some y ∧ image A y = images.get i := by
  let y := quotient p h (ds.get i) (es.get i) z w
  have hit : block? p h i ds es z w = some y := (block_iff ..).mpr ⟨positive,adj,rfl⟩
  refine ⟨y,hit,(extract_iff ..).mpr ⟨(check_iff ..).mpr hz,(check_iff ..).mpr hw,hit⟩,
    read_injective ?_⟩
  rw [read_image]
  exact quotient_image positive adj hz hw

theorem verified (hit : extract? p h A images i ds es z w = some y) :
    0 < h ∧ (∀ j, slot p (ds.get j) ≠ slot p (es.get j) ↔ j = i) ∧
    Equations p h A images ds z ∧ Equations p h A images es w ∧
    Poly.action A (read y) = read (images.get i) ∧ image A y = images.get i := by
  obtain ⟨left,right,readBlock⟩ := (extract_iff ..).mp hit
  obtain ⟨positive,adj,rfl⟩ := (block_iff ..).mp readBlock
  have hz := (check_iff ..).mp left
  have hw := (check_iff ..).mp right
  have eq := quotient_image positive adj hz hw
  exact ⟨positive,(neighbors_iff ..).mp adj,hz,hw,eq,read_injective ((read_image ..).trans eq)⟩

theorem outside_support (reject : ¬(0 < h ∧ neighbors p i ds es = true))
    (z w : Columns p h n) : block? p h i ds es z w = none := by
  rw [block?,ite_eq_right reject]

theorem honest (positive : 0 < h) (adj : neighbors p i ds es = true)
    (A : RingMatrix q (h*p.d) r n) (xs : Vector (Columns p h n) m) :
    extract? p h A (publicImages A xs) i ds es (fold p h ds xs) (fold p h es xs) =
      some (xs.get i) :=
  (extract_iff ..).mpr ⟨honest_rows ..,honest_rows ..,
    (block_iff ..).mpr ⟨positive,adj,recover_fold positive adj xs⟩⟩

end Cryptix.CertiAkita.Fp128.UnitShell.Recover
