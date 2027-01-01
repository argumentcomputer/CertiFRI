import CryptixProofs.CertiAkita.LinkGameSpecial

/-!
# Specialization to the actual seven transcript domains

For an AIR of the supported length the ideal parser specialized at
the labeled digest function is the executable parser, including its
failures. The extra round guard follows from the header and the range
traversal. Every hashed quadratic body is exactly the bytes read.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkGame

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest ofP3Digest_toP3Digest)
open Cryptix.CertiFRI
open Fp128 (F readScalar?)
open LinkDigest (Full Key Message Seed Bind toDigest fullHash)
open LinkWire (Transcript Rounds roundsStart wireSize reportCount componentCount momentCount)


private theorem agree_bind {A B : Type} {x : Option A} {f g : A → Option B}
    (agree : ∀ a, x = some a → f a = g a) :
    (x >>= f) = (x >>= g) := by
  cases x with
  | none => rfl
  | some a => exact agree a rfl

private theorem same_guard {A : Type} {p : Prop} [Decidable p] {f g : Unit → Option A}
    (agree : p → f () = g ()) :
    ((guard p : Option Unit) >>= f) = ((guard p : Option Unit) >>= g) := by
  by_cases h : p
  · rw [guard,ite_eq_left h]
    exact agree h
  · rw [guard,ite_eq_right h]
    rfl

private theorem use_value {A B : Type} {x : Option A} {v : A}
    {f : A → Option B} {y : Option B} (found : x = some v) (eq : f v = y) :
    (x >>= f) = y := by
  rw [found]
  exact eq

private theorem last_bind {A B : Type} {x y : Option A} {f : A → Option B}
    (same : x = y) : (x >>= f) = (y >>= f) := by rw [same]

attribute [local irreducible] WideAir.hashParts LinkDigest.hash fullHash LinkDigest.read
  LinkWire.gold? LinkWire.draw? LinkWire.report? LinkWire.moment? LinkWire.unsigned? readScalar?
  LinkWire.seedHash LinkWire.bodyHash LinkWire.sessionHash LinkWire.round? round? seed? bind?
  List.mapM List.foldlM

theorem replay_concrete (nv : ℕ) (ctx : ByteArray) (root : P3.Digest64)
    (air wire : ByteArray) (airBound : air.size ≤ 2^20) :
    replay? fullHash nv ctx root air wire = LinkWire.replay? nv ctx root air wire := by
  unfold replay? LinkWire.replay?
  apply same_guard
  intro selected
  apply same_guard
  intro valid
  simp only [LinkWire.validContext,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  have short : nv ≤ 32 := by omega
  apply agree_bind (x := LinkWire.unsigned? wire 0 4)
  intro nonce _
  apply same_guard
  intro live
  let seed := LinkWire.seedHash ctx root air nonce
  apply use_value (seed_concrete (root := root) valid.1.1.1 airBound live)
  apply agree_bind (x := (List.range componentCount).mapM (LinkWire.gold? seed))
  intro gold _
  apply agree_bind (x := (List.range reportCount).mapM (LinkWire.report? wire))
  intro reports _
  apply agree_bind (x := (List.range (componentCount*momentCount)).mapM (LinkWire.moment? wire))
  intro moments _
  let state0 := LinkWire.bodyHash seed wire
  apply use_value (bind_concrete seed (bind_size valid.2))
  apply agree_bind (x := LinkWire.draw? state0 0)
  intro r _
  apply agree_bind (x := LinkWire.draw? state0 1)
  intro s _
  apply agree_bind (x := LinkWire.draw? state0 2)
  intro w _
  exact last_bind (rounds_concrete wire ⟨state0,#[],#[]⟩ nv short)

end Cryptix.CertiAkita.LinkGame
