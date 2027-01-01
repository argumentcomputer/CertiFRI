import CryptixProofs.CertiAkita.LinkCubeData

/-!
# Shape facts independent of transcript generation

The algebraic argument needs an admitted arity and a full opening
point. The concrete wire receipt supplies both facts. An ideal-oracle
execution may establish them directly.
-/

namespace Cryptix.CertiAkita.LinkCube

open LinkCombined (lowPoint highPoint)
open LinkWire (Transcript)

theorem point_sizes_shape (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32)
    (size : t.point.size = t.nv) :
    (lowPoint t).size = t.nv/2 ∧ (highPoint t).size = t.nv/2 := by
  rw [lowPoint,highPoint,Array.size_extract,Array.size_extract]
  omega

variable {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript}

theorem selected (h : LinkWire.Receipt nv ctx root air wire t) : t.nv = 30 ∨ t.nv = 32 := by
  rw [h.nv_eq]
  exact h.selected

theorem point_length (h : LinkWire.Receipt nv ctx root air wire t) : t.point.size = t.nv :=
  h.sizes.2.2.2.2.trans h.nv_eq.symm

end Cryptix.CertiAkita.LinkCube
