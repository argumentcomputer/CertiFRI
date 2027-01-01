import Cryptix.CertiAkita.QuadField
import Cryptix.CertiAkita.ColumnWords

/-!
# One-digest quadratic challenge with a 24-bit work test

The first two little-endian 128-bit slots must be canonical
representatives. The high 24 bits of slot two must be zero.
The final 128-bit slot does not enter the test.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadDraw

open Cryptix.CertiBlake2b (Digest64)
open QuadField (p E)

def draw? (d : Digest64) : Option E :=
  let w := Qrom.unpack d
  if w.2.2.1.val < 2^104 then
    if re : w.1.val < p then
      if im : w.2.1.val < p then some ⟨⟨_,re⟩,⟨_,im⟩⟩ else none
    else none
  else none

theorem draw_iff (d : Digest64) (x : E) :
    draw? d = some x ↔
      (Qrom.unpack d).1.val = x.re.val ∧ (Qrom.unpack d).2.1.val = x.im.val ∧
      (Qrom.unpack d).2.2.1.val < 2^104 := by
  constructor
  · intro h
    unfold draw? at h
    dsimp only at h
    split at h <;> try contradiction
    rename_i work
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact ⟨rfl,rfl,work⟩
  · rintro ⟨re,im,work⟩
    have a : (Qrom.unpack d).1.val < p := by rw [re]; exact x.re.isLt
    have b : (Qrom.unpack d).2.1.val < p := by rw [im]; exact x.im.isLt
    rw [draw?]
    dsimp only
    rw [ite_eq_left work,dite_eq_left a,dite_eq_left b]
    have er : (⟨_,a⟩ : QuadField.F) = x.re := Fin.ext re
    have ei : (⟨_,b⟩ : QuadField.F) = x.im := Fin.ext im
    rw [er,ei]

end Cryptix.CertiAkita.QuadDraw
