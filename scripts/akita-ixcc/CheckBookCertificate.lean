import CheckWideCertificate
import Ix.Cert.Akita.Book
import CryptixProofs.CertiAkita.BookComplete

/-!
# Ix opening verifier and AIR replay on a common public root

This admission theorem certifies the functional checks on both byte
sections and carries forward the conditional three-query memory price.
It does not identify the two opened polynomials across fields or give
a quantum knowledge theorem for the lattice commitment.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Wide.Certificate

open Cryptix.CertiAkita Cryptix.CertiFRI.Qrom
open Cryptix.CertiWHIR (blake2bWhirOracle)
open Cryptix.CertiAkita.BlindedHop.Weighted
open WideAir (Public Obligations)
open WideBalance (Packet Policy)
open scoped Classical

def JointFault {W : Type} (m : Machine) (key d : ByteArray) (policy : Policy)
    (x : Public) (pick : Adv W → Packet) (st : Outcome W 3) :=
  let b := pick (verSavedAdv st.1)
  let H := WideBalance.db st.2
  ∃ o, reduceWith H m key d b.ctx b.pcs b.air = some o ∧
    ¬ ∃ t c, WideBalance.Decoded H x b o t ∧ Book.Verified o.pcs c ∧ WideBalance.Memory policy x o t

theorem fault_imp {W : Type} {m : Machine} {key d : ByteArray}
    {p : Policy} {x : Public} {pick : Adv W → Packet} (st : Outcome W 3)
    (bad : JointFault m key d p x pick st) : Fault m key d p x pick st := by
  obtain ⟨o,h,miss⟩ := bad
  obtain ⟨request,c,verified⟩ := (reduce_iff ..).mp h
  refine ⟨o,request,?_⟩
  rintro ⟨t,decoded,memory⟩
  exact miss ⟨t,c,decoded,Book.verified verified,memory⟩

def JointBound (m : Machine) (key d : ByteArray) (x : Public) :=
  ∀ {W : Type} [Fintype W] (policy : Policy) (pick : Adv W → Packet)
    {adv : Nat → QState (Adv W) → QState (Adv W)} (unitary : ∀ j, IsUnitary (adv j))
    {ψ : QState (Adv W)} (initial : IsUnitState ψ) (q : Nat), q+3 ≤ 2^64 →
    measProb (JointFault m key d policy x pick)
      (experiment (WideBalance.comp x pick) unitary initial q 3) ≤
        1/65536 * (((q+3 : Nat) : ℝ) / 2^128)^2

theorem jointBound {m : Machine} {key d : ByteArray} {x : Public}
    (h : Bound m key d x) : JointBound m key d x := by
  intro W inst p pick adv unitary ψ initial q small
  exact (measProb_mono fault_imp _).trans (h p pick unitary initial q small)

theorem opening_receipt (m : Machine) (key : ByteArray) (i : Input)
    (yes : checkOpeningAndAir m key i.outputDigest i.bytes.ctx i.bytes.pcs i.bytes.air = true) :
    ∃ (x : Public) (o : Obligations) (t : WideAirPrefix.Trace) (c : Book.Checked),
      statement? m key i.outputDigest = some x ∧ Pinned m key i.outputDigest x ∧
      reduceWith blake2bWhirOracle m key i.outputDigest i.bytes.ctx i.bytes.pcs i.bytes.air = some o ∧
      o.shape.valid = true ∧ WideAir.context x o.shape = i.bytes.ctx ∧
      WideAir.readFrame? o.shape i.bytes.ctx i.bytes.pcs = some o.pcs ∧
      o.air.root0 = o.pcs.root ∧ o.air.zWhir.size = o.shape.logN ∧ o.air.targets.size = 20 ∧
      Book.verifyOpening x i.bytes.ctx i.bytes.pcs = true ∧
      Book.Verified o.pcs c ∧ WideBalance.Decoded blake2bWhirOracle x i.bytes o t ∧
      JointBound m key i.outputDigest x := by
  obtain ⟨x,o,t,hx,hp,run,valid,ctx,frame,root,z,y,decoded,price⟩ :=
    request_receipt m key i (checked_request yes)
  obtain ⟨u,other,c,opened⟩ := (checked_both ..).mp yes
  obtain rfl := Option.some.inj (other.symm.trans run)
  have air := (request_iff ..).mp run
  obtain ⟨x',fixed,checked⟩ := air
  obtain rfl := Option.some.inj (fixed.symm.trans hx)
  have full := (Book.reduce_iff ..).mpr ⟨checked,c,opened⟩
  exact ⟨_,_,t,c,hx,hp,(reduce_iff ..).mpr ⟨run,c,opened⟩,
    valid,ctx,frame,root,z,y,Book.opened_same full,Book.verified opened,decoded,jointBound price⟩

end Ix.Cert.Akita.Wide.Certificate
