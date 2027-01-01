import Ix.Cert.Akita.Wide
import CryptixProofs.CertiAkita.WideResult

/-!
# Certificate for the public Ix wide opening request

A true result computes two claims requiring authentication. The
receipt connects this exact byte computation to the pinned statement,
the AIR equations and a three-query WHIR block-oracle experiment.
It does not assert that the lattice proof verifies or that the
original computation is sound.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Wide.Certificate

open Cryptix.CertiAkita
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiWHIR (blake2bWhirOracle)
open Cryptix.CertiAkita.BlindedHop.Weighted
open WideAir (Public Obligations)
open WideBalance (Packet Policy)
open scoped Classical

structure Input where
  outputDigest : ByteArray
  bytes : Packet

/-- The public input is fixed for the entire game. The measured
side information can select any candidate context and both sections. -/
def Fault {W : Type} (m : Machine) (key d : ByteArray) (policy : Policy)
    (x : Public) (pick : Adv W → Packet) (st : Outcome W 3) :=
  let b := pick (verSavedAdv st.1)
  let H := WideBalance.db st.2
  ∃ o, requestWith H m key d b.ctx b.pcs b.air = some o ∧
    ¬ ∃ t, WideBalance.Decoded H x b o t ∧ WideBalance.Memory policy x o t

def Bound (m : Machine) (key d : ByteArray) (x : Public) :=
  ∀ {W : Type} [Fintype W] (policy : Policy) (pick : Adv W → Packet)
    {adv : Nat → QState (Adv W) → QState (Adv W)} (unitary : ∀ j, IsUnitary (adv j))
    {ψ : QState (Adv W)} (initial : IsUnitState ψ) (q : Nat), q+3 ≤ 2^64 →
    measProb (Fault m key d policy x pick)
      (experiment (WideBalance.comp x pick) unitary initial q 3) ≤
        1/65536 * (((q+3 : Nat) : ℝ) / 2^128)^2

theorem bound {m : Machine} {key d : ByteArray} {x : Public}
    (fixed : statement? m key d = some x) : Bound m key d x := by
  intro W inst p pick adv unitary ψ initial q small
  have eq : Fault m key d p x pick = WideBalance.Failure p x pick := by
    funext st
    unfold Fault WideBalance.Failure
    dsimp only
    rw [requestWith,fixed]
    rfl
  rw [eq]
  exact WideBalance.memory_bound p x pick unitary initial q small

def Pinned (m : Machine) (key d : ByteArray) (x : Public) :=
  d.size = 32 ∧ ∃ p a n c, Binding.pins? m.route.root = some p ∧
    Binding.checkKey m.route.root p key = true ∧
    Binding.endorsed m.route.program = true ∧ allowed? m p = some a ∧ a.size = 144 ∧
    Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes 1 (fields a d) = .ok n ∧
    Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes n = .ok c ∧
    Cryptix.CertiFRI.P3.Digest64.ofBytes? m.route.program.vkDigest64.toBytes = some x.key ∧
    Cryptix.CertiFRI.P3.Digest64.ofBytes? c = some x.claim

theorem pinned {m : Machine} {key d : ByteArray} {x : Public}
    (fixed : statement? m key d = some x) : Pinned m key d x := by
  obtain ⟨bs,h,proj⟩ := Option.bind_eq_some_iff.mp fixed
  obtain ⟨len,p,a,ps,checked,endorse,allowed,size,rfl⟩ := (original_iff ..).mp h
  obtain ⟨n,c,h₁,h₂,h₃,h₄⟩ := (projected_iff ..).mp proj
  exact ⟨len,p,a,n,c,ps,checked,endorse,allowed,size,h₁,h₂,h₃,h₄⟩

/-- An IxCK admission statement about the public request checker.
It retains the PCS and the cross-field obligations in the output. -/
theorem request_receipt (m : Machine) (key : ByteArray) (i : Input)
    (yes : checkOpeningRequest m key i.outputDigest i.bytes.ctx i.bytes.pcs i.bytes.air = true) :
    ∃ (x : Public) (o : Obligations) (t : WideAirPrefix.Trace),
      statement? m key i.outputDigest = some x ∧ Pinned m key i.outputDigest x ∧
      requestWith blake2bWhirOracle m key i.outputDigest i.bytes.ctx i.bytes.pcs i.bytes.air = some o ∧
      o.shape.valid = true ∧ WideAir.context x o.shape = i.bytes.ctx ∧
      WideAir.readFrame? o.shape i.bytes.ctx i.bytes.pcs = some o.pcs ∧
      o.air.root0 = o.pcs.root ∧ o.air.zWhir.size = o.shape.logN ∧ o.air.targets.size = 20 ∧
      WideBalance.Decoded blake2bWhirOracle x i.bytes o t ∧ Bound m key i.outputDigest x := by
  obtain ⟨o,x,hx,h⟩ := (checked_iff ..).mp yes
  obtain ⟨valid,ctx,frame,_⟩ := WideAir.prepared h
  obtain ⟨_,_,_,root,z,y⟩ := (WideAir.prepare_iff _ _ _ _ _ o.shape o.pcs o.air).mp h
  obtain ⟨t,evidence⟩ := WideBalance.decode (b := i.bytes) h
  exact ⟨x,o,t,hx,pinned hx,(request_iff ..).mpr ⟨x,hx,h⟩,
    valid,ctx,frame,root,z,y,evidence,bound hx⟩

end Ix.Cert.Akita.Wide.Certificate
