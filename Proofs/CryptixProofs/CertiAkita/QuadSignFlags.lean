import CryptixProofs.CertiAkita.QuadSignCell
import CryptixProofs.CertiAkita.QuadWeightSpec

/-!
# Sign probes used in the quadratic matrix weight

Each probe reads both sign banks at the same bit index. Both signs
embed into the extension used by the sumcheck.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSign

open Cryptix.CertiFRI.P3 (Digest64)
open QuadField (K L)
open QuadCube (Index)

def flags (H : QuadWire.Channel) (seed : Digest64) (nv : ℕ) :
    LinkSign.Signs (Index nv) (Index nv) :=
  fun k => (fun i => QuadWeight.flag H seed 0 i.val k,
    fun j => QuadWeight.flag H seed 1 j.val k)

theorem map_sign (b : Bool) : algebraMap K L (sign b) = QuadWeight.sign b := by
  cases b <;> simp [sign,QuadWeight.sign]

end Cryptix.CertiAkita.QuadSign
