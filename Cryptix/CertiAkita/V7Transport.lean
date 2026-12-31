import Cryptix.CertiFRI.Stark.Pinned

/-!
# Transporting the executed pinned STARK verifier between challenger states

Ix and the Cryptix v7 batch program use distinct Lean structures for
their transcript state. This proof only requires simulation of the four
primitive operations, including the rejection flag. It follows the
actual tensor transcript in both folding modes and keeps the same
commitments, witnesses, opened values, and MMCS verifiers.
-/

namespace Cryptix.CertiAkita.V7Transport

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark

variable {S T F E D : Type}

structure Map (a : Challenger S F E D) (b : Challenger T F E D) (f : S → T) : Prop where
  absorb : ∀ s o, b.observe (f s) o = f (a.observe s o)
  ext : ∀ s, b.sampleExt (f s) = ((a.sampleExt s).1,f (a.sampleExt s).2)
  bits : ∀ s n, b.sampleBits (f s) n = ((a.sampleBits s n).1,f (a.sampleBits s n).2)
  valid : ∀ s, b.ok (f s) = a.ok s

namespace Map

variable {a : Challenger S F E D} {b : Challenger T F E D} {f : S → T}
  (h : Map a b f)

include h

theorem observeAll (s : S) (xs : List (Observation F E D)) :
    b.observeAll (f s) xs = f (a.observeAll s xs) := by
  unfold Challenger.observeAll
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,h.absorb,ih]

theorem witness (s : S) (n : Nat) (w : F) :
    b.checkWitness (f s) n w =
      ((a.checkWitness s n w).1,f (a.checkWitness s n w).2) := by
  simp only [Challenger.checkWitness,h.valid,h.absorb,h.bits]
  split
  · rfl
  · split <;> rfl

theorem indices (bits count : Nat) (s : S) :
    b.sampleIndices bits count (f s) = a.sampleIndices bits count s := by
  induction count generalizing s with
  | zero => rfl
  | succ i ih => simp only [Challenger.sampleIndices,h.bits,ih]

theorem many (n : Nat) (s : S) :
    sampleExtMany b n (f s) = ((sampleExtMany a n s).1,f (sampleExtMany a n s).2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [sampleExtMany,h.ext,ih]

theorem schedule [FieldOps E] (s : S) (width groups : Nat) :
    TensorSchedule.sample b (f s) width groups =
      ((TensorSchedule.sample a s width groups).1,f (TensorSchedule.sample a s width groups).2) := by
  simp only [TensorSchedule.sample,h.many]

variable [FieldOps F] [Inhabited D]

theorem commits (bits : Nat) (ds : Array D) (ws : Array F) (n : Nat) (s : S) :
    commitPhase b bits ds ws n (f s) =
      let v := commitPhase a bits ds ws n s
      (v.1,v.2.1,f v.2.2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [commitPhase,ih,h.absorb,h.witness,h.ext]

variable [FieldOps E] {P R : Type}

theorem tensor (s : S) (params : FriParams) (shape : ClaimShape)
    (vs : Array E) (proof : FriProof F E D P R) :
    transcriptFromTensor b (f s) params shape vs proof =
      transcriptFromTensor a s params shape vs proof := by
  simp only [transcriptFromTensor,transcriptTailTensor,h.observeAll,h.schedule,
    h.commits,h.witness,h.indices]

theorem multi (s : S) (params : FriParams) (shape : ClaimShape) (arities : List Nat)
    (vs : Array E) (proof : FriProof F E D P R) :
    transcriptFromTensorMulti b (f s) params shape arities vs proof =
      transcriptFromTensorMulti a s params shape arities vs proof := by
  simp only [transcriptFromTensorMulti,transcriptTailTensorMulti,h.observeAll,h.schedule,
    h.commits,h.witness,h.indices]

omit [Inhabited D] [FieldOps F] [FieldOps E] in
theorem lookup (s : S) :
    lookupChallenges b (f s) =
      let ch := lookupChallenges a s
      (ch.1,ch.2.1,f ch.2.2) := by
  simp only [lookupChallenges,h.ext,h.absorb]

omit [Inhabited D] [FieldOps F] [FieldOps E] in
theorem main (s : S) (proof : Proof F E D P R) :
    mainChallenges b (f s) proof =
      let ch := mainChallenges a s proof
      ⟨ch.alpha,ch.zeta,f ch.state⟩ := by
  simp only [mainChallenges,h.ext,h.absorb,h.observeAll]

variable [TwoAdicOps F] [ExtensionOps F E] (im : Mmcs F D) (fm : Mmcs E D)

theorem opening (s : S) (params : FriParams) (claims : Array (CommitmentOpening E D))
    (π : FriProof F E D im.MultiProof fm.MultiProof) :
    verifyClaimsFromTensor im fm b (f s) params claims π =
      verifyClaimsFromTensor im fm a s params claims π := by
  simp only [verifyClaimsFromTensor,verifyFromTensor,h.tensor]

theorem openingMulti (s : S) (params : FriParams) (claims : Array (CommitmentOpening E D))
    (π : FriProof F E D im.MultiProof fm.MultiProof) :
    verifyClaimsFromTensorMultiArity im fm b (f s) params claims π =
      verifyClaimsFromTensorMultiArity im fm a s params claims π := by
  simp only [verifyClaimsFromTensorMultiArity,verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule,h.multi]

variable (multiArity : Bool) (sys : System F D)
  (proof : Proof F E D im.MultiProof fm.MultiProof) (s : S)

theorem after (beta gamma acc z0 : E) (pins : Array (Array E)) :
    checkAfterChallengesPinned multiArity im fm b sys proof (f s) beta gamma acc z0 pins =
      checkAfterChallengesPinned multiArity im fm a sys proof s beta gamma acc z0 pins := by
  simp only [checkAfterChallengesPinned,h.main,h.opening,h.openingMulti]

variable [BEq D]

theorem shard (beta gamma z0 : E) (i : Nat) (header : ShardHeader F D)
    (pins : Array (Array E)) :
    shardOkPinned multiArity im fm b sys (f s) beta gamma z0 i header pins proof =
      shardOkPinned multiArity im fm a sys s beta gamma z0 i header pins proof := by
  simp only [shardOkPinned,h.absorb,h.after]

theorem batch (pb : PinnedBatchProof F E D im.MultiProof fm.MultiProof) :
    verifyBatchPinned multiArity im fm b (f s) sys pb =
      verifyBatchPinned multiArity im fm a s sys pb := by
  simp only [verifyBatchPinned,h.observeAll,h.ext,h.lookup,h.shard]

end Map

end Cryptix.CertiAkita.V7Transport
