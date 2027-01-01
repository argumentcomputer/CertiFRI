import Cryptix.CertiAkita.QuadDraw
import CryptixProofs.CertiAkita.Digest

/-! # Remaining 232 bits of an accepted quadratic-field digest -/

noncomputable section
namespace Cryptix.CertiAkita.QuadDraw

open Cryptix.CertiBlake2b (Digest64)
open QuadField (p F E)

open scoped Classical

set_option exponentiation.threshold 512

abbrev Spare := Fin (2^104) × Qrom.Word

private def widen (x : F) : Qrom.Word :=
  ⟨x.val,lt_trans x.isLt (by decide : p < 2^128)⟩

def join (v : E × Spare) : Digest64 :=
  Qrom.words.symm (widen v.1.re,widen v.1.im,
    ⟨v.2.1.val,lt_trans v.2.1.isLt (by decide : (2 : ℕ)^104 < 2^128)⟩,v.2.2)

theorem cover (d : Digest64) (x : E) (ok : draw? d = some x) :
    ∃ t, join (x,t) = d := by
  obtain ⟨re,im,work⟩ := (draw_iff d x).mp ok
  refine ⟨(⟨_,work⟩,(Qrom.unpack d).2.2.2),?_⟩
  have first : widen x.re = (Qrom.unpack d).1 := Fin.ext re.symm
  have second : widen x.im = (Qrom.unpack d).2.1 := Fin.ext im.symm
  unfold join
  dsimp only
  rw [first,second]
  exact Qrom.words.symm_apply_apply d

end Cryptix.CertiAkita.QuadDraw
