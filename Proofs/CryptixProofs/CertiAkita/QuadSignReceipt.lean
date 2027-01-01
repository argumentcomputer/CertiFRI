import CryptixProofs.CertiAkita.QuadSignBound
import CryptixProofs.CertiAkita.QuadHeaderData
import CryptixProofs.CertiAkita.QuadDotMoment
import CryptixProofs.CertiAkita.LinkLiftBounds

/-!
# Signed matrix checks at the parsed header

The commitment root in the seed input determines the matrix. If a
scaled entry exceeds the range and all true probes are short, the
digest row is charged to the first-stage sign test. If every scaled
entry is in range, every true diagonal fits the checked integer cap.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSign

open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open Cryptix.CertiFRI
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (toDigest)
open LinkCoin (signStream)
open QuadField (K)
open QuadCube (Index)
open QuadPath (channel)

theorem sign_receipt {X : P3.Digest64 → ℕ → ℕ → K} {A : WhirHashOracle}
    {x : WideAir.Public} {H : LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
    {o : OuterAirTransparentResult} {t : QuadWire.Header}
    (h : QuadHeader.Receipt H nv ctx o.root0 air wire t)
    (airEq : LinkCoin.air? A x h.startKey = some o)
    (dim : LinkAxis.nv? o.zWhir.size = some nv)
    (miss : SignMiss (fun i j : Index t.nv => X o.root0 i.val j.val)
      (flags (channel H) t.seed t.nv)) :
    SignBad X A x h.startKey (signStream.view H (toDigest t.seed)) := by
  rw [← h.nv_eq] at dim
  refine sign_bad (nv := t.nv) ?_ airEq dim
  have root : toP3Digest h.startKey.root = o.root0 := toP3Digest_ofP3Digest _
  unfold signMatrix
  rw [root]
  exact miss

theorem moments_bound {nv : ℕ} (sel : nv = 30 ∨ nv = 32) (M : QuadDot.Base nv)
    (a : LinkAxis.Axes) (good : ¬ Bad M) : LinkLift.Bounded (QuadDot.moments M a) := by
  have cells : Fintype.card (Index nv) * Fintype.card (Index nv) ≤ 2^32 := by
    simp only [Index,Fintype.card_fin]
    rcases sel with rfl | rfl <;> decide +kernel
  exact LinkLift.D_bound (Y := fun i j => (4 * M i j).valMinAbs)
    (QuadWeight.view nv a.a) (QuadWeight.view nv a.b) cells (all_centered good)

end Cryptix.CertiAkita.QuadSign
