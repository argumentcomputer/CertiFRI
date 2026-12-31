import Cryptix.CertiAkita.CommitBinding
import Cryptix.CertiAkita.AirPublic

/-!
# Selecting a commitment layer from an alternate disclosure

This diagnostic classifier is given a reference grid independently of
the received bytes. It inspects the disclosure, leaving transcript and
commitment checks in the original verifier unchanged.
-/

namespace Cryptix.CertiAkita.OuterAir.Disclosure

open Fp128.CommitBinding (Stage)

def stage? (s : Setup) (g : Grid) (b : ByteArray) : Option Stage := do
  let t ← decode? (openingBytes b)
  Fp128.CommitBinding.select s t g

/-- The selected layer admits two different actual inputs, each within
its own digit alphabet, and two equal images under one setup. -/
def MapEvent (s : Setup) (g : Grid) (b : ByteArray) (stage : Stage) : Prop :=
  ∃ t, decode? (openingBytes b) = some t ∧
    Fp128.CommitBinding.select s t g = some stage ∧ Fp128.CommitBinding.AtMap s t g stage

theorem stage_iff (s : Setup) (g : Grid) (b : ByteArray) (stage : Stage) :
    stage? s g b = some stage ↔ MapEvent s g b stage := by
  constructor
  · intro h
    unfold stage? at h
    obtain ⟨t,read,sel⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨t,read,sel,Fp128.CommitBinding.select_map s t g stage sel⟩
  · rintro ⟨t,read,sel,_⟩
    unfold stage?
    rw [read]
    exact sel

theorem mapEvent_unique (s : Setup) (g : Grid) (b : ByteArray) {i j : Stage}
    (hi : MapEvent s g b i) (hj : MapEvent s g b j) : i = j :=
  Option.some.inj (((stage_iff s g b i).mpr hi).symm.trans ((stage_iff s g b j).mpr hj))

end Cryptix.CertiAkita.OuterAir.Disclosure
