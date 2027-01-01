import CryptixProofs.CertiAkita.LinkGameReplay

noncomputable section
namespace Cryptix.CertiAkita.LinkGame

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest ofP3Digest_toP3Digest)
open Cryptix.CertiFRI
open Fp128 (F readScalar?)
open LinkDigest (Full Key Message Seed Bind toDigest fullHash)
open LinkWire (Transcript Rounds roundsStart wireSize reportCount componentCount momentCount)


attribute [local irreducible] WideAir.hashParts LinkDigest.hash fullHash LinkDigest.read
  LinkWire.gold? LinkWire.draw? LinkWire.report? LinkWire.moment? LinkWire.unsigned? readScalar?
  LinkWire.stepHash LinkWire.seedHash LinkWire.bodyHash

theorem bind_concrete {wire : ByteArray} (seed : P3.Digest64)
    (size : (wire.extract 4 roundsStart).size = 17904) :
    bind? fullHash seed wire = some (LinkWire.bodyHash seed wire) := by
  rw [bind?,dite_eq_left size,LinkDigest.bind_hash]
  exact congrArg some (toP3Digest_ofP3Digest _)

end Cryptix.CertiAkita.LinkGame
