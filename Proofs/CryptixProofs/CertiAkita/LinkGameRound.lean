import CryptixProofs.CertiAkita.LinkGameRead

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


private theorem same_bind {A B : Type} {x : Option A} {f g : A → Option B}
    (agree : ∀ a, x = some a → f a = g a) :
    (x >>= f) = (x >>= g) := by
  cases x with
  | none => rfl
  | some a => exact agree a rfl

attribute [local irreducible] WideAir.hashParts LinkDigest.hash fullHash LinkDigest.read
  LinkWire.gold? LinkWire.draw? LinkWire.report? LinkWire.moment? LinkWire.unsigned? readScalar?
  LinkWire.stepHash LinkWire.seedHash LinkWire.bodyHash

private theorem finish (t : Rounds) (c0 c2 : F) (d : Digest64) (next : P3.Digest64)
    (eq : d = toDigest next) :
    (do
      let x ← LinkDigest.read (row fullHash d)
      return (⟨toP3Digest d,t.bodies.push #[c0,c2],t.point.push x⟩ : Rounds)) =
    (do
      let x ← LinkWire.draw? next 3
      return (⟨next,t.bodies.push #[c0,c2],t.point.push x⟩ : Rounds)) := by
  have out : toP3Digest d = next :=
    (congrArg toP3Digest eq).trans (toP3Digest_ofP3Digest next)
  have input : LinkDigest.read (row fullHash d) = LinkWire.draw? next 3 :=
    (congrArg (fun v => LinkDigest.read (row fullHash v)) eq).trans (read_concrete next)
  rw [input,out]

private theorem absorbed (prev : P3.Digest64) (i : Fin 32) (c0 c2 : F)
    (bs : ByteArray) (bytes : bs = Fp128.le 16 c0.val ++ Fp128.le 16 c2.val) :
    fullHash (.inl (.step ⟨toDigest prev,i,c0,c2⟩)) =
      toDigest (LinkWire.stepHash prev i.val bs) :=
  (LinkDigest.full_step ⟨toDigest prev,i,c0,c2⟩).trans
    ((LinkDigest.step_hash prev i c0 c2).trans
      (congrArg (fun b => toDigest (LinkWire.stepHash prev i.val b)) bytes.symm))

theorem round_concrete (wire : ByteArray) (t : Rounds) (i : ℕ) (hi : i < 32) :
    round? fullHash wire t i = LinkWire.round? wire t i := by
  unfold round? LinkWire.round?
  refine same_bind (x := readScalar? wire (start i)) ?_
  intro c0 h0
  refine same_bind (x := readScalar? wire (start i + 16)) ?_
  intro c2 h2
  rw [dite_eq_left hi]
  exact finish t c0 c2 _ _ (absorbed t.state ⟨i,hi⟩ c0 c2 (LinkWire.body wire i)
    (LinkWire.body_canonical h0 h2))

end Cryptix.CertiAkita.LinkGame
