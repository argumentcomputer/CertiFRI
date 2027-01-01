import CheckLinkedSecurity
import CryptixProofs.CertiAkita.LinkCoinSecurity
import CryptixProofs.CertiAkita.LinkCoinCalls

/-!
# The complete linked challenge channel at the pinned Ix statement

The root-indexed matrix is fixed before the experiment. The packet is
chosen by measurement after quantum queries to the common hash table.
The bound leaves Akita opening errors explicit. Neither the AIR nor
the lattice transcript is replaced by an ideal function in this game.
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
open WideAir (Public Obligations)
open LinkWire (Transcript)
open Qrom (Prover probability xor)
open scoped Classical

def channel (H : Hash) (m : Machine) (key d : ByteArray) (b : Packet)
    (o : Obligations) (t : Transcript) (c : Book.Checked) :=
  ∃ x, statement? m key d = some x ∧ LinkCoin.Accept H blake2bWhirOracle x b o t c

theorem specialize_channel (m : Machine) (key d : ByteArray) (b : Packet)
    (o : Obligations) (t : Transcript) (c : Book.Checked) :
    channel blake m key d b o t c ↔
      linkedWith blake2bWhirOracle m key d b.ctx b.pcs b.air b.link = some (o,t,c) := by
  simp only [channel,LinkCoin.accept_iff,linkedWith,Option.bind_eq_bind,
    Option.bind_eq_some_iff,LinkCheck.Packet.run]

def channel_failure (m : Machine) (key d : ByteArray) (X : Source) (b : Packet) (H : Hash) :=
  ∃ o t c, channel H m key d b o t c ∧ ¬ LinkPath.Correct X o t

def channel_opening (m : Machine) (key d : ByteArray) (X : Source) (b : Packet) (H : Hash) :=
  ∃ o t c, channel H m key d b o t c ∧ LinkPath.OpeningError X o t

def ChannelBound (m : Machine) (key d : ByteArray) :=
  (∀ b o t c, channel blake m key d b o t c ↔
    linkedWith blake2bWhirOracle m key d b.ctx b.pcs b.air b.link = some (o,t,c)) ∧
  ∀ {W : Type} [Fintype W] (X : Source) (pick : W → Packet)
    (C : Prover Space Digest64 W) (Q : ℕ),
      probability C xor Q (fun w => channel_failure m key d X (pick w)) ≤
        probability C xor Q (fun w => channel_opening m key d X (pick w)) + LinkCoin.cost Q ∧
      (Q+36 ≤ 2^64 → LinkCoin.cost Q ≤ ((Q+36 : ℕ) : ℝ)^2 / 2^107) ∧
      (Q+36 = 2^64 → 1 < LinkCoin.cost Q)

attribute [local irreducible] LinkCoin.cost

theorem channel_bound {m : Machine} {key d : ByteArray} {x : Public}
    (fixed : statement? m key d = some x) : ChannelBound m key d := by
  refine ⟨specialize_channel m key d,?_⟩
  intro W inst X pick C Q
  refine ⟨?_,LinkCoin.cost_le Q,LinkCoin.cost_limit Q⟩
  have eq (b : Packet) (H : Hash) (o : Obligations) (t : Transcript) (c : Book.Checked) :
      channel H m key d b o t c ↔ LinkCoin.Accept H blake2bWhirOracle x b o t c := by
    simp only [channel,fixed,Option.some.injEq]
    exact ⟨fun ⟨_,eq,h⟩ => eq.symm ▸ h,fun h => ⟨x,rfl,h⟩⟩
  have failure : (fun w => channel_failure m key d X (pick w)) =
      fun w => LinkCoin.Failure X blake2bWhirOracle x (pick w) := by
    funext w H
    simp only [channel_failure,LinkCoin.Failure,eq]
  have opened : (fun w => channel_opening m key d X (pick w)) =
      fun w => LinkCoin.OpeningError X blake2bWhirOracle x (pick w) := by
    funext w H
    simp only [channel_opening,LinkCoin.OpeningError,eq]
  rw [failure,opened]
  exact LinkCoin.reduction X blake2bWhirOracle x pick C Q

end Ix.Cert.Akita.Wide.LinkedCertificate
