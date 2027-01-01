import CryptixProofs.CertiAkita.LinkDigestHead

/-!
# Oracle experiment for the packet parser

The four digest families controlling the round path use the supplied
oracle. The remaining field and session draws can use either the
concrete functions or a projection of the same ambient oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkGame

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest ofP3Digest_toP3Digest)
open Cryptix.CertiFRI
open Fp128 (F readScalar?)
open LinkDigest (Full Key Message Seed Bind toDigest fullHash)
open LinkWire (Transcript Rounds roundsStart wireSize reportCount componentCount momentCount)


def row (H : Full) (d : Digest64) : LinkDigest.Row :=
  fun j => H (.inr (((),d),j))

def seed? (H : Full) (ctx : ByteArray) (root : P3.Digest64)
    (air : ByteArray) (nonce : ℕ) : Option P3.Digest64 :=
  if h : ctx.size = 280 ∧ air.size ≤ 2^20 ∧ nonce < 16 then
    some (toP3Digest (H (.inl (.start
      ⟨ctx,toDigest root,air,⟨nonce,h.2.2⟩,h.1,h.2.1⟩))))
  else none

def bind? (H : Full) (seed : P3.Digest64) (wire : ByteArray) : Option P3.Digest64 :=
  if h : (wire.extract 4 roundsStart).size = 17904 then
    some (toP3Digest (H (.inl (.bind ⟨toDigest seed,wire.extract 4 roundsStart,h⟩))))
  else none

def start (i : ℕ) := roundsStart + 32*i

def round? (H : Full) (wire : ByteArray) (t : Rounds) (i : ℕ) : Option Rounds := do
  let c0 ← readScalar? wire (start i)
  let c2 ← readScalar? wire (start i + 16)
  if hi : i < 32 then
    let d := H (.inl (.step ⟨toDigest t.state,⟨i,hi⟩,c0,c2⟩))
    let x ← LinkDigest.read (row H d)
    return ⟨toP3Digest d,t.bodies.push #[c0,c2],t.point.push x⟩
  else none

structure Fields where
  gold : P3.Digest64 → ℕ → Option P3.Goldilocks
  draw : P3.Digest64 → ℕ → Option F
  session : P3.Digest64 → P3.Digest64 → P3.Digest64

def nativeFields : Fields := ⟨LinkWire.gold?,LinkWire.draw?,LinkWire.sessionHash⟩

def replay? (H : Full) (nv : ℕ) (ctx : ByteArray) (root : P3.Digest64)
    (air wire : ByteArray) (coins : Fields := nativeFields) : Option Transcript := do
  guard (nv = 30 ∨ nv = 32)
  guard (LinkWire.validContext ctx && air.size != 0 && wire.size == wireSize nv)
  let nonce ← LinkWire.unsigned? wire 0 4
  guard (nonce < 16)
  let seed ← seed? H ctx root air nonce
  let gold ← (List.range componentCount).mapM (coins.gold seed)
  let reports ← (List.range reportCount).mapM (LinkWire.report? wire)
  let moments ← (List.range (componentCount*momentCount)).mapM (LinkWire.moment? wire)
  let state0 ← bind? H seed wire
  let r ← coins.draw state0 0
  let s ← coins.draw state0 1
  let w ← coins.draw state0 2
  let rounds ← (List.range nv).foldlM (round? H wire) (Rounds.mk state0 #[] #[])
  return ⟨nv,nonce,reports.toArray,moments.toArray,seed,gold.toArray,state0,r,s,w,
    rounds.bodies,rounds.point,rounds.state,coins.session root rounds.state⟩

theorem bind_size {nv : ℕ} {wire : ByteArray} (len : wire.size = wireSize nv) :
    (wire.extract 4 roundsStart).size = 17904 := by
  rw [ByteArray.size_extract,len,wireSize]
  have fixed : roundsStart = 17908 := rfl
  omega

end Cryptix.CertiAkita.LinkGame
