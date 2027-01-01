import CheckLinkedCertificate

/-!
# Digest widths of an accepted pinned Ix proof

The original claim packs only the first eight 32-bit limbs of each
B2M16 root. The outer root and linked session use 64 bytes. The
inner commitment and reconstructed terminal checks use 32 bytes.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Wide.LinkedCertificate

open Cryptix.CertiAkita
open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR (blake2bWhirOracle)

private theorem append_limbs (b : ByteArray) (n : ℕ) (small : n ≤ 8) (init : ByteArray) :
    (List.range n).foldl (fun out j =>
      out ++ (b.extract 0 32).extract (4*j) (4*j+4) ++ Fp128.le 4 0) init =
    (List.range n).foldl (fun out j =>
      out ++ b.extract (4*j) (4*j+4) ++ Fp128.le 4 0) init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [ih (by omega),ByteArray.extract_extract,Nat.zero_add,Nat.zero_add,
      Nat.min_eq_left (by omega)]

theorem prefix_limbs (b : ByteArray) : limbs (b.extract 0 32) = limbs b := by
  simp only [limbs,LinkKernel.range_fold,pure_bind,Id.run_pure]
  exact append_limbs b 8 le_rfl _

theorem claim_widths (allowed out : ByteArray) :
    (Cryptix.B2M16.root allowed).toBytes.size = 64 ∧
    (Cryptix.B2M16.root out).toBytes.size = 64 ∧ (outputDigest out).size = 32 ∧
    fields allowed (outputDigest out) =
      Fp128.le 8 1 ++ Fp128.le 8 18 ++ Fp128.le 8 1 ++ Fp128.le 8 0 ++
      limbs ((Cryptix.B2M16.root allowed).toBytes.extract 0 32) ++
      limbs ((Cryptix.B2M16.root out).toBytes.extract 0 32) := by
  refine ⟨Cryptix.CertiBlake2b.Digest64.toBytes_size _,
    Cryptix.CertiBlake2b.Digest64.toBytes_size _,?_,?_⟩
  · rw [outputDigest,ByteArray.size_extract,Cryptix.CertiBlake2b.Digest64.toBytes_size]
    decide
  · rw [prefix_limbs (Cryptix.B2M16.root allowed).toBytes]
    rfl

structure Widths (f : WideAir.Frame) (t : LinkWire.Transcript) (c : Book.Checked) : Prop where
  outer : f.root.toBytes.size = 64
  seed : t.seed.toBytes.size = 64
  steps : t.state0.toBytes.size = 64 ∧ t.finalState.toBytes.size = 64
  session : t.session.toBytes.size = 64
  fixedId : Spongefish.sessionId.size = 32
  inner : ∃ cm, Book.groupDigest? c.transcript.profile f.group = some cm ∧ cm.size = 32
  e : BookTerminal.digest c.recovered.e = c.transcript.terminal.data.eDigest ∧
    c.transcript.terminal.data.eDigest.size = 32
  lastT : BookTerminal.digest c.recovered.t = c.transcript.terminal.data.tDigest ∧
    c.transcript.terminal.data.tDigest.size = 32

theorem widths {f : WideAir.Frame} {t : LinkWire.Transcript} {c : Book.Checked}
    (h : LinkCheck.Verified f t c) : Widths f t c := by
  obtain ⟨_,_,start,_⟩ := h.replay.start
  obtain ⟨catalog,key,_⟩ := start.state
  exact ⟨Digest64.toBytes_size _,Digest64.toBytes_size _,
    ⟨Digest64.toBytes_size _,Digest64.toBytes_size _⟩,Digest64.toBytes_size _,
    Spongefish.sessionId_size,⟨LinkCheck.commitment catalog f.group,
      (LinkCheck.digest_iff ..).mpr ⟨start.count,catalog,key,rfl⟩,Cryptix.Sha3.sha3_256_size _⟩,
    ⟨h.terminal.eDigest,h.replay.wire.terminal.eDigest.2⟩,
    ⟨h.terminal.tDigest,h.replay.wire.terminal.tDigest.2⟩⟩

theorem accepted_widths (m : Machine) (key : ByteArray) (i : Input)
    (yes : checkLinked m key i.outputDigest i.bytes.ctx i.bytes.pcs i.bytes.air i.bytes.link = true) :
    i.outputDigest.size = 32 ∧ ∃ o t c,
      linkedWith blake2bWhirOracle m key i.outputDigest i.bytes.ctx i.bytes.pcs
        i.bytes.air i.bytes.link = some (o,t,c) ∧
      o.air.root0 = o.pcs.root ∧ Widths o.pcs t c := by
  obtain ⟨_,o,t,c,_,pin,run,receipt,_⟩ := linked_receipt m key i yes
  exact ⟨pin.1,o,t,c,run,receipt.publicAir.root,widths receipt.opened⟩

end Ix.Cert.Akita.Wide.LinkedCertificate
