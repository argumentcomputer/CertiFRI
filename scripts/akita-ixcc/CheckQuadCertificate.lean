import Ix.Cert.Akita.Quadratic
import CheckWideCertificate
import CryptixProofs.CertiAkita.QuadSecurity
import CryptixProofs.CertiAkita.QuadWidths
import CryptixProofs.CertiAkita.QuadCalls

/-!
# Ix receipt for the quadratic opening request

The target checks a request. Authentication of its claimed value
and soundness of the AIR remain separate obligations. The probability
inequality uses a single ideal oracle for the seven link domains and
a fixed BLAKE2b AIR verifier. It quantifies over a source fixed before
the experiment and the measured packet choices of the prover.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Wide.QuadCertificate

open Cryptix.CertiAkita
open Cryptix.CertiWHIR (blake2bWhirOracle)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space blake)
open LinkPath (Hash)
open QuadCheck (Packet)
open QuadColumn (Source)
open Qrom (Prover probability xor)
open scoped Classical

structure Input where
  outputDigest : ByteArray
  bytes : Packet

def request (m : Machine) (key d : ByteArray) (b : Packet) (H : Hash) :=
  quadWith blake2bWhirOracle (QuadPath.channel H) m key d b.ctx b.air b.quad b.value

def BadColumns (m : Machine) (key d : ByteArray) (X : Source) (b : Packet) (H : Hash) :=
  ∃ o c, request m key d b H = some (o,c) ∧ ¬ QuadGame.Correct X o c

def BadOpening (m : Machine) (key d : ByteArray) (X : Source) (b : Packet) (H : Hash) :=
  ∃ o c, request m key d b H = some (o,c) ∧ ¬ QuadGame.Matches X o c

def ChannelBound (m : Machine) (key d : ByteArray) : Prop :=
  (∀ b : Packet, checkQuadRequest m key d b.ctx b.air b.quad b.value = true ↔
    (request m key d b blake).isSome = true) ∧
  ∀ {W : Type} [Fintype W] (X : Source) (pick : W → Packet)
    (C : Prover Space Digest64 W) (Q : ℕ), Q+36 ≤ 2^64 →
    probability C xor Q (fun w => BadColumns m key d X (pick w)) ≤
      probability C xor Q (fun w => BadOpening m key d X (pick w)) +
        (((Q+36 : ℕ) : ℝ)/2^128)^2/32

theorem channel_bound {m : Machine} {key d : ByteArray} {x : WideAir.Public}
    (fixed : statement? m key d = some x) : ChannelBound m key d := by
  constructor
  · intro b
    rw [request,QuadPath.channel_blake]
    rfl
  intro W inst X pick C Q small
  have eq (b : Packet) (H : Hash) :
      request m key d b H =
        QuadCheck.reduceWith blake2bWhirOracle (QuadPath.channel H) x b := by
    rw [request,quadWith,fixed]
    rfl
  have cols : (fun w => BadColumns m key d X (pick w)) =
      fun w => QuadGame.Failure X blake2bWhirOracle x (pick w) := by
    funext w H
    simp only [BadColumns,QuadGame.Failure,eq]
  have opened : (fun w => BadOpening m key d X (pick w)) =
      fun w => QuadGame.OpeningError X blake2bWhirOracle x (pick w) := by
    funext w H
    simp only [BadOpening,QuadGame.OpeningError,eq]
  rw [cols,opened]
  exact QuadGame.explicit_reduction X blake2bWhirOracle x pick C Q small

theorem request_receipt (m : Machine) (key : ByteArray) (i : Input)
    (yes : checkQuadRequest m key i.outputDigest i.bytes.ctx i.bytes.air
      i.bytes.quad i.bytes.value = true) :
    ∃ x o c a, statement? m key i.outputDigest = some x ∧
      Certificate.Pinned m key i.outputDigest x ∧
      request m key i.outputDigest i.bytes blake = some (o,c) ∧
      QuadGame.Run blake2bWhirOracle x i.bytes blake o c a ∧
      QuadCalls.Supported blake blake2bWhirOracle x i.bytes o c ∧
      i.bytes.value.size = 32 ∧ c.request.session.toBytes.size = 64 ∧
      o.root0.toBytes.size = 64 ∧ c.request.point.size = c.header.nv ∧
      ((c.header.nv = 30 ∧ i.bytes.quad.size = 19952 ∧ c.request.bytes.size = 1056) ∨
       (c.header.nv = 32 ∧ i.bytes.quad.size = 20088 ∧ c.request.bytes.size = 1120)) ∧
      ChannelBound m key i.outputDigest := by
  obtain ⟨o,c,x,fixed,red⟩ := (quad_request_iff ..).mp yes
  rw [← QuadPath.channel_blake] at red
  obtain ⟨a,run⟩ := QuadGame.run (b := i.bytes) red
  obtain ⟨v,s,root,n,shape⟩ := run.widths
  refine ⟨x,o,c,a,fixed,Certificate.pinned fixed,?_,run,
    QuadCalls.supported_of_run run,v,s,root,n,shape,channel_bound fixed⟩
  rw [request,quadWith,fixed]
  exact red

end Ix.Cert.Akita.Wide.QuadCertificate
