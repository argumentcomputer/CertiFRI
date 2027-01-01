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

theorem read_concrete (d : P3.Digest64) :
    LinkDigest.read (row fullHash (toDigest d)) = LinkWire.draw? d 3 := by
  rw [← LinkDigest.read_hash d]
  apply congrArg LinkDigest.read
  exact funext (LinkDigest.full_draw _)

end Cryptix.CertiAkita.LinkGame
