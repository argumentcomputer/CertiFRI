import CryptixProofs.CertiAkita.QuadColumnData

/-!
# Reindexing the reduced p275 matrix into AIR columns

The shared layout theorem acts on Goldilocks cells. To apply it,
encode the already decoded cell in its original auxiliary type.
The encode/decode identity is pointwise, so no relationship between
the two large prime fields is needed.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadColumn

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkAxis (Axes Domain view low high combine mixer)

private def recode (X : Source) : LinkPath.Source :=
  fun root i j => LinkLift.encodeCell (decodeCell (X root i j))

private theorem recode_values (X : Source) (root : Digest64) (n : ℕ)
    (o : OuterAirTransparentResult) :
    LinkCoin.values (recode X) root n o = values X root n o := by
  funext c
  simp only [LinkCoin.values,values,LinkCoin.sourceCell,sourceCell,recode,
    LinkLift.gold_encodeCell,decode_model]

private theorem recode_moments (X : Source) (root : Digest64) (t : LinkWire.Transcript)
    (a : Axes) :
    LinkLift.reduce (QuadDot.moments (matrix X root t.nv) a) =
      LinkLift.weighted (LinkPath.matrix (recode X) root t) (view t a.a) (view t a.b) := by
  rw [QuadDot.moments,LinkLift.reduce_D,LinkLift.weighted]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [LinkPath.matrix,recode,LinkLift.gold_encodeCell,decode_model]
  rfl

theorem reduce_columns (X : Source) (root : Digest64) {t : LinkWire.Transcript}
    {o : OuterAirTransparentResult} {a : Axes} (h : Domain t o)
    (left : view t a.a = low t o) (right : view t a.b = high t o) :
    LinkLift.reduce (QuadDot.moments (matrix X root t.nv) a) =
      combine (values X root t.nv o) (mixer t) := by
  rw [recode_moments X root t a,left,right,← LinkAxis.highAt_mixer,
    LinkAxis.weighted_at h,← LinkCoin.values_eq _ _ h,recode_values]

end Cryptix.CertiAkita.QuadColumn
