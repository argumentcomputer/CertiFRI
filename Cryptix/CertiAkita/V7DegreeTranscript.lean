import Cryptix.CertiAkita.V7Degree

/-!
# Degree restriction preserves all transcript inputs

The key's circuit data, fixed commitment and FRI parameters are shared.
The initial challenger state is held fixed. Changing the degree ceiling
therefore preserves the batch first message, all pinned opening claims,
their commitments and geometry, and both tensor transcripts. No part
of this argument changes a transcript seed or authenticates a new key.
-/

namespace Cryptix.CertiAkita.V7Degree

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark

variable {σ F E D P R : Type}

variable (sys : System F D) (d : Nat)

theorem key_data :
    (reduce sys d).circuits = sys.circuits ∧
    (reduce sys d).preprocessedIndices = sys.preprocessedIndices ∧
    (reduce sys d).preprocessedCommit = sys.preprocessedCommit ∧
    (reduce sys d).fri = sys.fri := ⟨rfl,rfl,rfl,rfl⟩

theorem pins_eq (pre : BatchPreamble F D) (pins : Array (Array (Array E))) :
    pinsOk (reduce sys d) pre pins = pinsOk sys pre pins := rfl

theorem fixed_activity (pre : BatchPreamble F D) :
    Admissible.fixedActiveOk (reduce sys d) pre = Admissible.fixedActiveOk sys pre := rfl

theorem first_message [FieldOps F] (pre : BatchPreamble F D) :
    batchFirstMessage (EF := E) (reduce sys d) pre = batchFirstMessage sys pre := rfl

variable [FieldOps F] [FieldOps E] [TwoAdicOps F] [ExtensionOps F E]
  (proof : Stark.Proof F E D P R) (zeta z0 : E) (pins : Array (Array E))

theorem openings :
    openingClaimsPinned (reduce sys d) proof zeta z0 pins =
      openingClaimsPinned sys proof zeta z0 pins := rfl

theorem geometry :
    let old := openingClaimsPinned sys proof zeta z0 pins
    let cur := openingClaimsPinned (reduce sys d) proof zeta z0 pins
    claimShape cur = claimShape old ∧
    cur.map (·.commitment) = old.map (·.commitment) ∧
    claimPoints cur = claimPoints old ∧ claimValues cur = claimValues old ∧
    scheduleOfShape (reduce sys d).fri (claimShape cur) =
      scheduleOfShape sys.fri (claimShape old) := ⟨rfl,rfl,rfl,rfl,rfl⟩

variable [Inhabited D] (chal : Challenger σ F E D) (s : σ)

theorem transcripts :
    let old := openingClaimsPinned sys proof zeta z0 pins
    let cur := openingClaimsPinned (reduce sys d) proof zeta z0 pins
    transcriptFromTensor chal s (reduce sys d).fri (claimShape cur)
      (claimValues cur) proof.openingProof =
      transcriptFromTensor chal s sys.fri (claimShape old)
        (claimValues old) proof.openingProof ∧
    transcriptFromTensorMulti chal s (reduce sys d).fri (claimShape cur)
      (scheduleOfShape (reduce sys d).fri (claimShape cur)) (claimValues cur) proof.openingProof =
      transcriptFromTensorMulti chal s sys.fri (claimShape old)
        (scheduleOfShape sys.fri (claimShape old)) (claimValues old) proof.openingProof :=
  ⟨rfl,rfl⟩

omit [Inhabited D] in
theorem fri_shapes :
    let old := openingClaimsPinned sys proof zeta z0 pins
    let cur := openingClaimsPinned (reduce sys d) proof zeta z0 pins
    Fri.shapeOk (reduce sys d).fri (claimShape cur) (cur.map (·.commitment))
      (claimPoints cur) (claimValues cur) proof.openingProof =
      Fri.shapeOk sys.fri (claimShape old) (old.map (·.commitment))
        (claimPoints old) (claimValues old) proof.openingProof ∧
    shapeOkMultiArity (scheduleOfShape (reduce sys d).fri (claimShape cur)) (reduce sys d).fri
      (claimShape cur) (cur.map (·.commitment)) (claimPoints cur) (claimValues cur) proof.openingProof =
      shapeOkMultiArity (scheduleOfShape sys.fri (claimShape old)) sys.fri (claimShape old)
        (old.map (·.commitment)) (claimPoints old) (claimValues old) proof.openingProof :=
  ⟨rfl,rfl⟩

end Cryptix.CertiAkita.V7Degree
