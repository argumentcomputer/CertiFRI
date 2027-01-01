import CryptixProofs.CertiAkita.DirectPairSingleRows
import CryptixProofs.CertiAkita.DirectPairWireLists

/-!
# Wire bounds for the seven rows of either single observation

Both observations fit the fixed evidence format, independently
of which row passes the score check. The signed response uses its
own centered bound in the same metadata field as the path rows.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F K L)
open Reduction (Header)
open DigitCheck (shape Ranged)
open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadProduct (encodeRow encodeRow_size)
open QuadSuccessor (Columns RowConflict)
open Fold

open DigitCheck (Edge Shape)
open ExtractRegistry (blocks positions)

open Cryptix.CertiAkita.Direct.Sequential (Packet Record)
open TraceLine (Hash)

variable {κ : Type} [ShellTape κ]

namespace Wire

theorem sourceOutputs_covered (h : Header) (s cells u : Array F) :
    Covered (sourceOutputs h s cells u) := by
  have w : width (shape .first h.x.profile).wide = h.x.profile.width := by
    cases h.x.profile <;> rfl
  dsimp only [sourceOutputs]
  refine Covered.append (path _ _ ?_) (Covered.append (path _ _ ?_)
    (Covered.cons (shapeFits (sourceZ_shape _)) empty))
  · rw [← w]
    exact .opening
  · rw [← w]
    exact .image

theorem carriedOutputs_covered (h : Second.Header) (s u v : Array F) :
    Covered (carriedOutputs h s u v) := by
  have half : Second.blocks h.a / 2 = blocks (shape .second h.a) := by
    cases h.a <;> rfl
  dsimp only [carriedOutputs]
  refine Covered.append (path _ _ ?_) (Covered.append (path _ _ (.narrow .first))
    (Covered.cons (shapeFits (childZ_shape _)) empty))
  rw [half]
  exact .narrow .second

end Wire
end Cryptix.CertiAkita.Direct.Product.Physical.Pair
