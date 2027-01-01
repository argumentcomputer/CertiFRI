import CryptixProofs.CertiAkita.QuadPathSpaceLabel

/-!
# Oracle-parameterized quadratic transcript

All calls in a valid header or live round use the shared finite
digest space. The functions are total so the concrete specialization
also agrees outside the supported parser shapes.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space Seed toDigest blake payload put put_size put_inj)
open LinkPath (Hash)
open Fp128 (le le_size)


open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open LinkCoin (signIndex signPlace signBuffer)

def seedFrom (H : Hash) (ctx : ByteArray) (root : P3.Digest64) (air : ByteArray)
    (nonce : ℕ) : P3.Digest64 :=
  if h : ctx.size = 280 ∧ air.size ≤ 2^20 ∧ nonce < 16 then
    toP3Digest (H (parent (.start
      ⟨ctx,toDigest root,air,⟨nonce,h.2.2⟩,h.1,h.2.1⟩)))
  else QuadWire.concrete.seed ctx root air nonce

def signFrom (H : Hash) (seed : P3.Digest64) (side index : ℕ) : ByteArray :=
  if h : side < 2 ∧ index < 65536 then
    signBuffer fun b =>
      H (signPlace (toDigest seed) (signIndex (decide (side = 1)) ⟨index,h.2⟩ b))
  else QuadWire.concrete.signs seed side index

def bindFrom (H : Hash) (seed : P3.Digest64) (bytes : ByteArray) : P3.Digest64 :=
  if h : bytes.size = 17908 then
    toP3Digest (H (parent (.bind ⟨toDigest seed,bytes,h⟩)))
  else QuadWire.concrete.bind seed bytes

def stepFrom (H : Hash) (d : P3.Digest64) (i : ℕ) (bytes : ByteArray) : P3.Digest64 :=
  if h : i < 32 ∧ bytes.size = 68 then
    toP3Digest (H (parent (.step ⟨toDigest d,⟨i,h.1⟩,bytes,h.2⟩)))
  else QuadWire.concrete.step d i bytes

def channel (H : Hash) : QuadWire.Channel where
  seed := seedFrom H
  gold := (LinkCoin.fields H).gold
  signs := signFrom H
  bind := bindFrom H
  step := stepFrom H
  draw d i := H (drawPlace (toDigest d) i)
  session r d := toP3Digest (H (sessionPlace r d))

theorem channel_seed (H : Hash) (ctx : ByteArray) (root : P3.Digest64) (air : ByteArray)
    (nonce : ℕ) (hc : ctx.size = 280) (ha : air.size ≤ 2^20) (hn : nonce < 16) :
    (channel H).seed ctx root air nonce =
      toP3Digest (H (parent (.start ⟨ctx,toDigest root,air,⟨nonce,hn⟩,hc,ha⟩))) := by
  change seedFrom H ctx root air nonce = _
  rw [seedFrom,dite_eq_left (And.intro hc (And.intro ha hn))]

theorem channel_gold (H : Hash) :
    (channel H).gold = (LinkCoin.fields H).gold := rfl

theorem channel_sign (H : Hash) (d : P3.Digest64) (side : Bool) (i : Fin 65536) :
    (channel H).signs d side.toNat i.val =
      signBuffer (fun b => H (signPlace (toDigest d) (signIndex side i b))) := by
  change signFrom H d side.toNat i.val = _
  have good : side.toNat < 2 ∧ i.val < 65536 := ⟨Bool.toNat_lt side,i.isLt⟩
  have eq : decide (side.toNat = 1) = side := by cases side <;> rfl
  rw [signFrom,dite_eq_left good,eq]

theorem channel_bind (H : Hash) (d : P3.Digest64) (bytes : ByteArray)
    (len : bytes.size = 17908) :
    (channel H).bind d bytes =
      toP3Digest (H (parent (.bind ⟨toDigest d,bytes,len⟩))) := by
  change bindFrom H d bytes = _
  rw [bindFrom,dite_eq_left len]

theorem channel_step (H : Hash) (d : P3.Digest64) (i : ℕ) (bytes : ByteArray)
    (hi : i < 32) (len : bytes.size = 68) :
    (channel H).step d i bytes =
      toP3Digest (H (parent (.step ⟨toDigest d,⟨i,hi⟩,bytes,len⟩))) := by
  change stepFrom H d i bytes = _
  rw [stepFrom,dite_eq_left (And.intro hi len)]

theorem channel_draw (H : Hash) (d : P3.Digest64) (i : ℕ) :
    (channel H).draw d i = H (drawPlace (toDigest d) i) := rfl

theorem channel_session (H : Hash) (r d : P3.Digest64) :
    (channel H).session r d = toP3Digest (H (sessionPlace r d)) := rfl

end Cryptix.CertiAkita.QuadPath
