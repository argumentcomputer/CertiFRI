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

theorem seed_concrete {ctx air : ByteArray} {root : P3.Digest64} {nonce : ℕ}
    (size : ctx.size = 280) (bound : air.size ≤ 2^20) (live : nonce < 16) :
    seed? fullHash ctx root air nonce = some (LinkWire.seedHash ctx root air nonce) := by
  rw [seed?,dite_eq_left (And.intro size (And.intro bound live)),
    LinkDigest.start_hash]
  exact congrArg some (toP3Digest_ofP3Digest _)

end Cryptix.CertiAkita.LinkGame
