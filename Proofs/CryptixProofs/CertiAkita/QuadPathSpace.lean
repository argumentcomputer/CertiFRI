import CryptixProofs.CertiAkita.QuadPathSpaceSeparate
import CryptixProofs.CertiAkita.QuadPathSpaceChannel

/-!
# Exact specialization of the quadratic transcript channel

The same bounded space and length-framed BLAKE2b inputs are used
for all seven callbacks. No sampler success is assumed. In particular
the specialization preserves all rejection and work failures.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space Seed toDigest blake payload put put_size put_inj)
open LinkPath (Hash)
open Fp128 (le le_size)


open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toBytes_ofP3Digest toP3Digest_ofP3Digest)
open LinkCoin (signBuffer signIndex signPlace)
open WideAir (hashParts)

private theorem by_label {x : Space} (tag : String) (parts : List ByteArray)
    (h : x.label = (tag.toUTF8,payload parts)) :
    blake x = toDigest (hashParts tag parts) := by
  change LinkDigest.concrete x.label = _
  rw [h,LinkDigest.concrete_eq]

attribute [local irreducible] WideAir.hashParts blake LinkDigest.concrete LinkWire.seedHash
  LinkCoin.signPlace

theorem seed_blake : seedFrom blake = QuadWire.concrete.seed := by
  funext ctx root air n
  unfold seedFrom
  split
  · rename_i h
    let s : Seed := ⟨ctx,toDigest root,air,⟨n,h.2.2⟩,h.1,h.2.1⟩
    have same : blake (parent (.start s)) = toDigest (LinkWire.seedHash ctx root air n) :=
      (congrFun LinkDigest.place_hash (.inl (.start s))).trans
        (LinkDigest.start_hash ctx root air ⟨n,h.2.2⟩ h.1 h.2.1)
    exact (congrArg toP3Digest same).trans (toP3Digest_ofP3Digest _)
  · rfl

private theorem sign_block (d : P3.Digest64) (side : Bool) (i : Fin 65536) (b : Fin 2) :
    (blake (signPlace (toDigest d) (signIndex side i b))).toBytes =
      (hashParts "IX.Akita.LSign01" [d.toBytes,le 1 side.toNat,le 4 i.val,le 4 b.val]).toBytes := by
  rw [LinkCoin.signPlace_hash]
  simp only [toDigest,toBytes_ofP3Digest]

theorem sign_blake (d : P3.Digest64) (side : Bool) (i : Fin 65536) :
    signBuffer (fun b => blake (signPlace (toDigest d) (signIndex side i b))) =
      LinkWire.signBytes d side.toNat i.val := by
  have live : side.toNat < 2 ∧ i.val < 2^32 := ⟨Bool.toNat_lt side,by omega⟩
  rw [signBuffer,sign_block,sign_block,LinkWire.signBytes,ite_eq_left live]
  rfl

theorem signs_blake : signFrom blake = QuadWire.concrete.signs := by
  funext d side i
  unfold signFrom
  split
  · rename_i h
    have code : (decide (side = 1)).toNat = side := by
      have small : side = 0 ∨ side = 1 := by omega
      rcases small with rfl|rfl <;> rfl
    have eq := sign_blake d (decide (side = 1)) ⟨i,h.2⟩
    rw [code] at eq
    exact eq
  · rfl

theorem bind_blake : bindFrom blake = QuadWire.concrete.bind := by
  funext d bytes
  unfold bindFrom
  split
  · rename_i size
    have h := by_label (x := parent (.bind ⟨toDigest d,bytes,size⟩))
      "IX.Akita.QBody01" [(toDigest d).toBytes,bytes] rfl
    rw [toBytes_ofP3Digest] at h
    exact (congrArg toP3Digest h).trans (toP3Digest_ofP3Digest _)
  · rfl

theorem step_blake : stepFrom blake = QuadWire.concrete.step := by
  funext d i bytes
  unfold stepFrom
  split
  · rename_i good
    have h := by_label (x := parent (.step ⟨toDigest d,⟨i,good.1⟩,bytes,good.2⟩))
      "IX.Akita.QStep01" [(toDigest d).toBytes,le 4 i,bytes] rfl
    rw [toBytes_ofP3Digest] at h
    exact (congrArg toP3Digest h).trans (toP3Digest_ofP3Digest _)
  · rfl

theorem draw_blake (d : P3.Digest64) (i : ℕ) :
    blake (drawPlace (toDigest d) i) = QuadWire.concrete.draw d i := by
  have h := by_label (x := drawPlace (toDigest d) i)
    "IX.Akita.QDraw01" [(toDigest d).toBytes,le 4 i,le 4 0] rfl
  rw [toBytes_ofP3Digest] at h
  exact h

theorem session_blake (r d : P3.Digest64) :
    toP3Digest (blake (sessionPlace r d)) = QuadWire.concrete.session r d := by
  have h := by_label (x := sessionPlace r d) "IX.Akita.QOpen01" [r.toBytes,d.toBytes] rfl
  exact (congrArg toP3Digest h).trans (toP3Digest_ofP3Digest _)

theorem channel_blake : channel blake = QuadWire.concrete := by
  rw [channel,QuadWire.concrete,QuadWire.Channel.mk.injEq]
  exact ⟨seed_blake,congrArg LinkGame.Fields.gold LinkCoin.fields_blake,signs_blake,
    bind_blake,step_blake,funext fun d => funext fun i => draw_blake d i,
    funext fun r => funext fun d => session_blake r d⟩

end Cryptix.CertiAkita.QuadPath
