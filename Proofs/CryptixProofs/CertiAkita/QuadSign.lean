import CryptixProofs.CertiAkita.QuadSignFlags
import CryptixProofs.CertiAkita.QuadSignRate
import CryptixProofs.CertiAkita.QuadPathSpace

/-!
# Quadratic signed probes on the verifier's digest rows

The first digest contains 512 bits and the second supplies the
remaining 192. The balanced projection retains both axes at every
probe index, also when the smaller matrix uses only a prefix of each
bank. The rate applies to a fixed matrix and a uniform digest row.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSign

open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiFRI.P3 (Digest64)
open LinkDigest (blake toDigest)
open LinkCoin (SignRow takeSigns signStream signAt signIndex signPlace)
open QuadField (K)
open QuadPath (channel)

theorem sign_rate {n : ℕ} (size : n ≤ 65536) (X : Fin n → Fin n → K) :
    FractionLE (fun v : SignRow => SignMiss X (takeSigns n v)) (1/2^290) := by
  simp only [LinkCoin.takeSigns_eq size]
  exact (miss_rate X).comap (LinkCoin.signs_balanced size)

attribute [local irreducible] signPlace LinkCoin.signBuffer channel

theorem flag_eq (H : LinkPath.Hash) (seed : Digest64) (side : Bool) (i : Fin 65536)
    (k : Fin 704) :
    QuadWeight.flag (channel H) seed side.toNat i.val k =
      signAt (signStream.view H (toDigest seed)) side i k := by
  rw [QuadWeight.flag,QuadPath.channel_sign]
  exact (LinkCoin.selected_bit (fun b => H (signPlace (toDigest seed) (signIndex side i b)))
    k).symm

theorem flags_eq (H : LinkPath.Hash) (seed : Digest64) {nv : ℕ}
    (sel : nv = 30 ∨ nv = 32) :
    flags (channel H) seed nv =
      takeSigns (2^(nv/2)) (signStream.view H (toDigest seed)) := by
  rw [LinkCoin.takeSigns_eq (LinkCoin.sign_width sel)]
  funext k
  apply Prod.ext
  · funext i
    exact flag_eq H seed false (Fin.castLE (LinkCoin.sign_width sel) i) k
  · funext i
    exact flag_eq H seed true (Fin.castLE (LinkCoin.sign_width sel) i) k

theorem flags_blake (seed : Digest64) {nv : ℕ} (sel : nv = 30 ∨ nv = 32) :
    flags QuadWire.concrete seed nv =
      takeSigns (2^(nv/2)) (signStream.view blake (toDigest seed)) := by
  rw [← QuadPath.channel_blake]
  exact flags_eq blake seed sel

end Cryptix.CertiAkita.QuadSign
