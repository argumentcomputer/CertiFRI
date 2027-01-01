import Cryptix.CertiAkita.QuadDraw

/-!
# Three quadratic draws with one work requirement

The r digest enforces the 24-bit test. The independent s and w
digests use only their first two limbs. A noncanonical coordinate
in any digest rejects the entire triple.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadDraw

open Cryptix.CertiBlake2b (Digest64)
open QuadField (p E)

def plain? (d : Digest64) : Option E :=
  let slots := Qrom.unpack d
  if re : slots.1.val < p then
    if im : slots.2.1.val < p then some ⟨⟨_,re⟩,⟨_,im⟩⟩ else none
  else none

def post? (v : Fin 3 → Digest64) : Option (E × E × E) := do
  let r ← draw? (v 0)
  let s ← plain? (v 1)
  let w ← plain? (v 2)
  return (r,s,w)

theorem plain_iff (d : Digest64) (x : E) :
    plain? d = some x ↔
      (Qrom.unpack d).1.val = x.re.val ∧ (Qrom.unpack d).2.1.val = x.im.val := by
  constructor
  · intro h
    unfold plain? at h
    dsimp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨re,im⟩
    have a : (Qrom.unpack d).1.val < p := by rw [re]; exact x.re.isLt
    have b : (Qrom.unpack d).2.1.val < p := by rw [im]; exact x.im.isLt
    rw [plain?]
    dsimp only
    rw [dite_eq_left a,dite_eq_left b]
    have er : (⟨_,a⟩ : QuadField.F) = x.re := Fin.ext re
    have ei : (⟨_,b⟩ : QuadField.F) = x.im := Fin.ext im
    rw [er,ei]

theorem post_iff (v : Fin 3 → Digest64) (r s w : E) :
    post? v = some (r,s,w) ↔
      draw? (v 0) = some r ∧ plain? (v 1) = some s ∧ plain? (v 2) = some w := by
  constructor
  · intro h
    obtain ⟨a,left,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,mid,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,last,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,pair⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact ⟨left,mid,last⟩
  · rintro ⟨left,mid,last⟩
    simp only [post?,left,mid,last,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

end Cryptix.CertiAkita.QuadDraw
