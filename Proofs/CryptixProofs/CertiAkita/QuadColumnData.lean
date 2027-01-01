import CryptixProofs.CertiAkita.LinkCoinMixer
import CryptixProofs.CertiAkita.QuadDotMoment

/-!
# Fixed columns for the quadratic link

The source determines a p275 matrix for each commitment root. A cell
is decoded by taking the centered representative of four times the
entry and dividing by four in Goldilocks. This fixes all twenty
column evaluations before sampling the quintic mixer.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadColumn

open Cryptix.CertiFRI.P3 (Digest64 Fp5Model GoldilocksField)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Cryptix.CertiWHIR.Exec.Hop4AirSound (eqPointBitWeight)
open QuadField (K)
open LinkCoin (cellIndex)

abbrev Source := Digest64 → ℕ → ℕ → K

def matrix (X : Source) (root : Digest64) (n : ℕ) : QuadDot.Base n :=
  fun i j => X root i.val j.val

def decodeCell (x : K) : GoldilocksField := ((4*x).valMinAbs : GoldilocksField) / 4

def gold (x : K) : Fp5Model := ((4*x).valMinAbs : Fp5Model) / 4

theorem decode_model (x : K) : Fp5Model.embedHom (decodeCell x) = gold x := by
  rw [decodeCell,map_div₀,map_intCast,map_ofNat,gold]

def sourceCell (X : Source) (root : Digest64) (nv : ℕ) (o : OuterAirTransparentResult)
    (c : Fin 20) (n : LinkAxis.Row o) : K :=
  X root (cellIndex o c n % 2^(nv/2)) (cellIndex o c n / 2^(nv/2))

def values (X : Source) (root : Digest64) (nv : ℕ) (o : OuterAirTransparentResult) :
    Fin 20 → Fp5Model :=
  fun c => ∑ n : LinkAxis.Row o,
    gold (sourceCell X root nv o c n) * eqPointBitWeight o.zWhir n.val

theorem values_opening (X : Source) (root : Digest64) (nv : ℕ)
    (o : OuterAirTransparentResult) (c : Fin 20) :
    values X root nv o c = LinkAxis.opening o (decodeCell ∘ sourceCell X root nv o c) := by
  simp only [values,LinkAxis.opening,Function.comp_apply,decode_model]

end Cryptix.CertiAkita.QuadColumn
