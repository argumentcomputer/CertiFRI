import CheckWideCertificate
import CheckLinkedChannel
import CryptixProofs.CertiAkita.LinkCoin
import CryptixProofs.CertiAkita.LinkResult

/-!
# Public Ix certificate for the linked CPU experiment

The conclusion includes the pinned public statement, complete functional
verification and a single-oracle bound on the complete link channel.
The opening error stays explicit. The first memory challenges are
priced in a separate experiment. Full verifier soundness remains open.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Wide.LinkedCertificate

open Cryptix.CertiAkita
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiWHIR (blake2bWhirOracle)
open Cryptix.CertiAkita.BlindedHop.Weighted
open WideAir (Public)
open LinkCheck (Packet)
open scoped Classical

structure Input where
  outputDigest : ByteArray
  bytes : Packet

def Fault {W : Type} (m : Machine) (key d : ByteArray) (p : WideBalance.Policy)
    (x : Public) (pick : Adv W → Packet) (st : Outcome W 3) :=
  let b := pick (verSavedAdv st.1)
  let H := WideBalance.db st.2
  ∃ o t c, linkedWith H m key d b.ctx b.pcs b.air b.link = some (o,t,c) ∧
    ¬ ∃ u, WideBalance.Decoded H x b.bytes o u ∧ WideBalance.Memory p x o u

def PrefixBound (m : Machine) (key d : ByteArray) (x : Public) :=
  ∀ {W : Type} [Fintype W] (p : WideBalance.Policy) (pick : Adv W → Packet)
    {adv : Nat → QState (Adv W) → QState (Adv W)} (unitary : ∀ j, IsUnitary (adv j))
    {ψ : QState (Adv W)} (initial : IsUnitState ψ) (q : Nat), q+3 ≤ 2^64 →
    measProb (Fault m key d p x pick)
      (experiment (LinkCheck.comp x pick) unitary initial q 3) ≤
        1/65536 * (((q+3 : Nat) : ℝ) / 2^128)^2

theorem prefix_bound {m : Machine} {key d : ByteArray} {x : Public}
    (fixed : statement? m key d = some x) : PrefixBound m key d x := by
  intro W inst p pick adv unitary ψ initial q small
  have eq : Fault m key d p x pick = LinkCheck.Failure p x pick := by
    funext st
    unfold Fault LinkCheck.Failure
    dsimp only
    rw [linkedWith,fixed]
    rfl
  rw [eq]
  exact LinkCheck.memory_bound p x pick unitary initial q small

theorem linked_receipt (m : Machine) (key : ByteArray) (i : Input)
    (yes : checkLinked m key i.outputDigest i.bytes.ctx i.bytes.pcs i.bytes.air i.bytes.link = true) :
    ∃ x o t c, statement? m key i.outputDigest = some x ∧
      Certificate.Pinned m key i.outputDigest x ∧
      linkedWith blake2bWhirOracle m key i.outputDigest i.bytes.ctx i.bytes.pcs
        i.bytes.air i.bytes.link = some (o,t,c) ∧
      LinkCheck.Receipt blake2bWhirOracle x i.bytes o t c ∧
      LinkCoin.Supported LinkDigest.blake blake2bWhirOracle x i.bytes o t c ∧
      PrefixBound m key i.outputDigest x ∧ SumcheckBound m key i.outputDigest ∧
      ChannelBound m key i.outputDigest := by
  obtain ⟨o,t,c,x,fixed,prepared,bridge,opened⟩ := (linked_checked ..).mp yes
  have done := (LinkCheck.reduce_iff ..).mpr ⟨prepared,bridge,opened⟩
  exact ⟨x,o,t,c,fixed,Certificate.pinned fixed,
    (linked_iff ..).mpr ⟨x,fixed,prepared,bridge,opened⟩,
    LinkCheck.receipt done,LinkCoin.supported ((LinkCoin.accept_iff ..).mpr done),
    prefix_bound fixed,sumcheck_bound fixed,channel_bound fixed⟩

end Ix.Cert.Akita.Wide.LinkedCertificate
