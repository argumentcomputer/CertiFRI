import Cryptix.CertiAkita.CommitBindingEvidence
import CryptixProofs.CertiAkita.AirExample

/-!
# Relating the public AIR residual to exact commitment maps

The four events partition the alternate disclosure event even outside
the acceptance experiment. They make no independence assumption about
the setup or any of its overlapping matrix views.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128

namespace Disclosure

theorem otherGrid_maps (s : Setup) (g : Grid) (b : ByteArray) (h : OtherGrid s g b) :
    ∃ stage, MapEvent s g b stage := by
  obtain ⟨t,read,ne,eq⟩ := h
  obtain ⟨stage,sel,bad⟩ := CommitBinding.commit_maps s t g ne eq
  exact ⟨stage,t,read,sel,bad⟩

theorem mapEvent_otherGrid (s : Setup) (g : Grid) (b : ByteArray) {stage : CommitBinding.Stage}
    (h : MapEvent s g b stage) : OtherGrid s g b := by
  obtain ⟨t,read,sel,_⟩ := h
  exact ⟨t,read,(CommitBinding.select_iff s t g).mp ⟨stage,sel⟩⟩

theorem otherGrid_iff (s : Setup) (g : Grid) (b : ByteArray) :
    OtherGrid s g b ↔ ∃! stage, MapEvent s g b stage := by
  constructor
  · intro h
    obtain ⟨stage,bad⟩ := otherGrid_maps s g b h
    exact ⟨stage,bad,fun _ bad' => mapEvent_unique s g b bad' bad⟩
  · rintro ⟨_,bad,_⟩
    exact mapEvent_otherGrid s g b bad

end Disclosure

namespace Example

theorem alternate_maps (b : ByteArray) (h : Alternate b)
    (s : Disclosure.Setup) (hs : Fp128.setup? seed = some s)
    (pin : Fp128.commit s (grid rows) = commitment) :
    ∃ stage, Disclosure.MapEvent s (grid rows) b stage :=
  Disclosure.otherGrid_maps s (grid rows) b (alternate_collision b h s hs pin)

theorem alternate_iff (b : ByteArray) (s : Disclosure.Setup)
    (hs : Fp128.setup? seed = some s) (pin : Fp128.commit s (grid rows) = commitment) :
    Alternate b ↔ ∃! stage, Disclosure.MapEvent s (grid rows) b stage := by
  rw [← Disclosure.otherGrid_iff]
  refine ⟨fun h => alternate_collision b h s hs pin, ?_⟩
  rintro ⟨t,read,ne,eq⟩
  exact ⟨s,t,hs,read,ne,eq.trans pin⟩

end Example

end Cryptix.CertiAkita.OuterAir
