import Ix.Cert.Akita.MatrixRequest
import CheckWideCertificate
import CryptixProofs.CertiAkita.QuadFoldHonest

/-!
# Pinned first-fold challenge and its QROM reduction

The theorem retains a missing authentication or matrix disagreement
as an event in the same experiment. Authentication requires concrete
setup, commitment, response, scalar and partial checks. No bound on
a lattice assumption or claim of total soundness is made here.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Wide.MatrixCertificate

open Cryptix.CertiAkita
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiWHIR (blake2bWhirOracle)
open QuadRoot (Packet)
open QuadFold (Policy Reader Issue base Ready Conflict)
open LinkPath (Hash)
open LinkDigest (Space blake)
open Qrom (Prover probability xor)
open scoped Classical

structure Input where
  outputDigest : ByteArray
  bytes : Packet

def request (m : Machine) (key d : ByteArray) (b : Packet) (H : Hash) :=
  matrixWith blake2bWhirOracle (QuadRoot.oracle H) (QuadPath.channel H) (QuadFold.oracle H)
    m key d b.ctx b.cm b.air b.tail

def Incorrect (m : Machine) (key d : ByteArray) (P : Policy) (b : Packet) (H : Hash) :=
  ∃ out, request m key d b H = some out ∧
    ¬QuadGame.Correct (P.source (QuadRootSplit.roots H)) out.air out.checked

def Unresolved {W : Type} (m : Machine) (key d : ByteArray) (P : Policy)
    (read : Reader W) (w : W) (b : Packet) (H : Hash) :=
  ∃ out k, request m key d b H = some out ∧ (base b).key? = some k ∧
    ((¬ ∃ s, Ready P read w H k out s) ∨
      ∃ s, Ready P read w H k out s ∧ Conflict P read w H k out s)

def Bound (m : Machine) (key d : ByteArray) : Prop :=
  (∀ b : Packet, request m key d b blake = firstChallenge? m key d b.ctx b.cm b.air b.tail) ∧
  ∀ {W : Type} [Fintype W] (P : Policy) (read : Reader W) (pick : W → Packet)
    (C : Prover Space Digest64 W) (Q : ℕ), Q+36 ≤ 2^64 →
      probability C xor Q (fun w => Incorrect m key d P (pick w)) ≤
        probability C xor Q (fun w => Unresolved m key d P read w (pick w)) +
          (5/128) * (((Q+36 : ℕ) : ℝ)/2^128)^2

theorem channel_bound {m : Machine} {key d : ByteArray} {x : WideAir.Public}
    (fixed : statement? m key d = some x) : Bound m key d := by
  constructor
  · intro b
    rw [request,QuadRoot.oracle_blake,QuadPath.channel_blake,QuadFold.oracle_blake]
    rfl
  intro W inst P read pick C Q cap
  have run (b : Packet) (H : Hash) :
      request m key d b H = QuadFold.issue blake2bWhirOracle H x b := by
    rw [request,matrixWith,fixed]
    rfl
  have failure : (fun w => Incorrect m key d P (pick w)) =
      fun w => QuadFold.Failure P blake2bWhirOracle x (pick w) := by
    funext w H
    simp only [Incorrect,QuadFold.Failure,run]
  have residual : (fun w => Unresolved m key d P read w (pick w)) =
      fun w => QuadFold.Unresolved P read blake2bWhirOracle x w (pick w) := by
    funext w H
    simp only [Unresolved,QuadFold.Unresolved,run]
  rw [failure,residual]
  exact QuadFold.explicit_reduction P read blake2bWhirOracle x pick C Q cap

theorem request_receipt (m : Machine) (key : ByteArray) (i : Input)
    (yes : checkMatrixRequest m key i.outputDigest i.bytes.ctx i.bytes.cm
      i.bytes.air i.bytes.tail = true) :
    ∃ x out k a, statement? m key i.outputDigest = some x ∧
      Certificate.Pinned m key i.outputDigest x ∧
      request m key i.outputDigest i.bytes blake = some out ∧
      QuadFold.Run blake2bWhirOracle x i.bytes blake out k a ∧
      QuadFold.Supported blake blake2bWhirOracle x i.bytes out ∧
      QuadFold.Honest out k blake ∧ i.bytes.size < 100000 ∧
      i.bytes.cm = QuadProduct.encodeRow k.row ∧
      i.bytes.tail.size = QuadWire.size k.profile.nv + 32 + 256 ∧
      out.air.root0 = QuadRoot.hash k ∧ out.challenge = QuadFold.seed out.statement ∧
      (∀ j, QuadLane.draw blake out.challenge j = QuadFold.lane out.challenge j) ∧
      Bound m key i.outputDigest := by
  obtain ⟨out,x,fixed,red⟩ := (matrix_iff ..).mp yes
  have accepted : QuadFold.issue blake2bWhirOracle blake x i.bytes = some out := by
    rw [QuadFold.issue_blake]
    exact red
  obtain ⟨k,a,r⟩ := QuadFold.run accepted
  have h := r.source.root
  rw [QuadRoot.oracle_blake] at h
  have challenge := ((QuadFold.issue_iff ..).mp red).2.2.2
  refine ⟨x,out,k,a,fixed,Certificate.pinned fixed,?_,r,QuadFold.supported accepted,
    QuadFold.honest_of_run r,r.cap,r.bytes.2.1,r.bytes.2.2.1,h,challenge,
    QuadLane.draw_blake _,channel_bound fixed⟩
  rw [request,matrixWith,fixed]
  exact accepted

end Ix.Cert.Akita.Wide.MatrixCertificate
