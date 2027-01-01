import Ix.Cert.Akita.Linked
import CryptixProofs.CertiAkita.LinkPathSecurity

/-!
# Linked sumcheck reduction at the pinned Ix statement

The prover selects four arbitrary sections after querying the hash
oracle in superposition. Only the seed, report binding, step and
round challenge families are idealized. The opening and algebraic
events retain their probabilities in that same experiment.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Wide.LinkedCertificate

open Cryptix.CertiAkita
open Cryptix.CertiWHIR (blake2bWhirOracle)
open Cryptix.CertiBlake2b (Digest64)
open LinkCheck (Packet)
open LinkDigest (Space blake)
open LinkPath (Hash Source)
open Qrom (Prover probability xor)
open scoped Classical

def ideal (H : Hash) (m : Machine) (key d : ByteArray) (b : Packet) := do
  let x ← statement? m key d
  LinkPath.run H blake2bWhirOracle x b

theorem specialize (m : Machine) (key d : ByteArray) (b : Packet) :
    ideal blake m key d b =
      linkedWith blake2bWhirOracle m key d b.ctx b.pcs b.air b.link := by
  unfold ideal linkedWith
  exact congrArg (fun f => Option.bind (statement? m key d) f)
    (funext fun x => LinkPath.run_blake blake2bWhirOracle x b)

def BadColumns (m : Machine) (key d : ByteArray) (X : Source) (b : Packet) (H : Hash) :=
  ∃ o t c, ideal H m key d b = some (o,t,c) ∧ ¬LinkPath.Correct X o t

def Unpriced (m : Machine) (key d : ByteArray) (X : Source) (b : Packet) (H : Hash) :=
  ∃ o t c, ideal H m key d b = some (o,t,c) ∧
    (LinkPath.OpeningError X o t ∨ LinkPath.SampleError X o t)

def SumcheckBound (m : Machine) (key d : ByteArray) :=
  (∀ b : Packet, (ideal blake m key d b).isSome =
    checkLinked m key d b.ctx b.pcs b.air b.link) ∧
  ∀ {W : Type} [Fintype W] (X : Source) (pick : W → Packet)
    (C : Prover Space Digest64 W) (Q : ℕ), Q+36 ≤ 2^64 →
    probability C xor Q (fun w => BadColumns m key d X (pick w)) ≤
      probability C xor Q (fun w => Unpriced m key d X (pick w)) +
        (((Q+36 : ℕ) : ℝ)^2 / 2^108 + 286720 / 2^512)

theorem sumcheck_bound {m : Machine} {key d : ByteArray} {x : WideAir.Public}
    (fixed : statement? m key d = some x) : SumcheckBound m key d := by
  constructor
  · intro b
    rw [specialize]
    rfl
  · intro W inst X pick C Q small
    have failed : (fun w => BadColumns m key d X (pick w)) =
        fun w (H : Hash) => LinkPath.Failure X blake2bWhirOracle x (pick w)
          (H ∘ LinkDigest.place) := by
      funext w H
      unfold BadColumns LinkPath.Failure
      rw [ideal,fixed]
      rfl
    have residual : (fun w => Unpriced m key d X (pick w)) =
        fun w (H : Hash) => LinkPath.Residual X blake2bWhirOracle x (pick w)
          (H ∘ LinkDigest.place) := by
      funext w H
      unfold Unpriced LinkPath.Residual
      rw [ideal,fixed]
      rfl
    rw [failed,residual]
    exact LinkPath.price_columns_explicit X blake2bWhirOracle x pick C Q small

end Ix.Cert.Akita.Wide.LinkedCertificate
