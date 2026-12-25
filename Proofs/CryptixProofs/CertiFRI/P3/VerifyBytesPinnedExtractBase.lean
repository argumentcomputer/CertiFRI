import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractBinField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseKeyed
import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinnedBase

/-!
# Straight-line extraction for the pinned byte-level verifier with base-field tables

The byte-level extractor for keys generated from fixed traces (`extractBytes`,
`P3/VerifyBytesPinnedExtractKeyed.lean`) selects, at every pair (shard, active circuit), a member
of the Johnson ball of the pair under the base-field rows committed in the byte-level log, or `0`
(`pinnedSelect`). On an accepted batch every trace height, with the blowup, lies within the
two-adic subgroup of Goldilocks (the shape check of the opening protocol), so for
`1 < θ * 2 ^ lb` every coordinate of every extracted tuple has Goldilocks coefficients
(`tuplesBase_pinnedSelect`), with no probabilistic argument. For keys whose constraints pass
`Admissible.constraintsPlainOk`, a witness of base-field tuples gives base-field tables of the
fixed and main traces on which every zero of every circuit vanishes on every row in
`GoldilocksField = ZMod p` (`exists_stageOneTables`).

## Validity of the extracted family

`ExtractedPlainBaseBytes` (integer balance) and `ExtractedFieldPlainBaseBytes` (balance in the
field) say that the stage-1 projections of the extracted family satisfy `PlainWitness`,
respectively `FieldWitnessPlain`, and have base-field tables (`StageOneTables`): their witness part
is the body of `BatchStatementHoldsPlainBase`, respectively `BatchStatementHoldsFieldPlainBase`.
`ExtractedPlainBaseValidBytes`, `ExtractedFieldPlainBaseValidBytes` add that the extracted
stage-1 tuples are the only pinned members of their stage-1 balls (`StageOneUnique`).

## Event implications

On an accepted batch, the validity predicates of `P3/VerifyBytesPinnedExtractKeyed.lean` and
`P3/VerifyBytesPinnedExtractBinField.lean` imply the new ones
(`extractedPlainBaseValidBytes_of_valid`, `extractedFieldPlainBaseValidBytes_of_valid`, and the
non-unique forms). So every bound on the event "accepted and not valid" bounds the event
"accepted and not base-valid", and the theorems below are the existing knowledge theorems composed
with these implications, with the same hypotheses and bounds, plus `constraintsPlainOk`.

## Main results

* `selBytes`, `ExtractedPlainBaseBytes`, `ExtractedFieldPlainBaseBytes`,
  `ExtractedPlainBaseValidBytes`, `ExtractedFieldPlainBaseValidBytes`.
* `ExtractedPlainBaseBytes.holds`, `ExtractedFieldPlainBaseBytes.holds`: a valid base extraction
  gives the plain base statement.
* `tuplesBase_selBytes`: on an accepted batch the extracted family has Goldilocks coefficients.
* `extractedPlainBaseValidBytes_of_valid`, `extractedFieldPlainBaseValidBytes_of_valid`: the event
  implications.
* `verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base`,
  `verifyBytesPinned_knowledge_v6_569_keyed_checked_plain_base`: integer balance.
* `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`,
  `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_plain_field_base`: balance in the field.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedExtract VerifyBytesPinnedExtractMulti
  VerifyBytesPinnedExtractField
open Polynomial

/-! ## The extracted family and its validity -/

/-- The committed rows of the byte-level Merkle entries of `l`, read as base-field rows. -/
noncomputable abbrev rowsBytes (sys : System Goldilocks Digest) (l : Log ByteAns) :
    Compiled.Committed Fp3Model Digest :=
  starkModel.baseRows
    (spongeCommittedRow (merkleLogOf (fslots := 32) (slots := sys.fri.numQueries + 1) l))

/-- **The family extracted from the byte-level log** `l` for the key digest `d` and the pinned
batch `pb`: the selection of `ExtractedValidBytes`. -/
noncomputable abbrev selBytes (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (pb : PinnedBatch) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  pinnedSelect starkModel (sys.withFixedCommit d) (rowsBytes sys l) θ pb.batch.proofs pb.pinned
    (byteChals k₀ sys l d pb).1 (byteChals k₀ sys l d pb).2.1 (byteChals k₀ sys l d pb).2.2
    pb.batch.preamble

theorem extractBytes_eq_selBytes (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (proofBytes : ByteArray) :
    extractBytes k₀ sys θ l d proofBytes = selBytes k₀ sys θ l d (pinnedBatchOf proofBytes) :=
  rfl

/-- **The stage-1 projections of the extracted family satisfy the plain statement with
base-field tables**: `PlainWitness` (degrees, fixed columns equal to the fixed traces on every
row, every zero vanishing on every row, integer lookup balance) and base-field tables for them
(`StageOneTables`, constants read through `Goldilocks.toZMod`), the body of
`BatchStatementHoldsPlainBase`. -/
def ExtractedPlainBaseBytes (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest)
    (pb : PinnedBatch) : Prop :=
  ∃ t, PlainWitness starkModel sys T B pb.batch.preamble
      (fun h p => projTuple1 _ (selBytes k₀ sys θ l d pb h p)) ∧
    StageOneTables starkModel sys T Goldilocks.toZMod pb.batch.preamble
      (fun h p => projTuple1 _ (selBytes k₀ sys θ l d pb h p)) t

/-- **The stage-1 projections of the extracted family satisfy the plain field statement with
base-field tables**: `FieldWitnessPlain` and `StageOneTables`, the body of
`BatchStatementHoldsFieldPlainBase`. -/
def ExtractedFieldPlainBaseBytes (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest)
    (pb : PinnedBatch) : Prop :=
  ∃ t, FieldWitnessPlain starkModel sys T B pb.batch.preamble
      (fun h p => projTuple1 _ (selBytes k₀ sys θ l d pb h p)) ∧
    StageOneTables starkModel sys T Goldilocks.toZMod pb.batch.preamble
      (fun h p => projTuple1 _ (selBytes k₀ sys θ l d pb h p)) t

/-- **The extracted family is valid with base-field tables**: `ExtractedPlainBaseBytes`, and its
stage-1 tuples are the only members of their stage-1 balls under the committed rows of the
byte-level log that take the pinned values at the `z₀` read off it (`StageOneUnique`). -/
def ExtractedPlainBaseValidBytes (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest)
    (pb : PinnedBatch) : Prop :=
  ExtractedPlainBaseBytes k₀ sys T B θ l d pb ∧
    StageOneUnique starkModel (sys.withFixedCommit d) θ (rowsBytes sys l) pb.batch.preamble
      (starkModel.ext.toModel (byteChals k₀ sys l d pb).1) (batchPinVals starkModel pb.pinned)
      (selBytes k₀ sys θ l d pb)

/-- **The extracted family is valid with base-field tables and balance in the field**:
`ExtractedFieldPlainBaseBytes` and `StageOneUnique`. -/
def ExtractedFieldPlainBaseValidBytes (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest)
    (pb : PinnedBatch) : Prop :=
  ExtractedFieldPlainBaseBytes k₀ sys T B θ l d pb ∧
    StageOneUnique starkModel (sys.withFixedCommit d) θ (rowsBytes sys l) pb.batch.preamble
      (starkModel.ext.toModel (byteChals k₀ sys l d pb).1) (batchPinVals starkModel pb.pinned)
      (selBytes k₀ sys θ l d pb)

section Holds

variable {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
  {B : BatchBounds} {θ : ℝ} {l : Log ByteAns} {d : Digest} {pb : PinnedBatch}

/-- A valid base extraction is a witness of the plain statement with base-field tables. -/
theorem ExtractedPlainBaseBytes.holds (h : ExtractedPlainBaseBytes k₀ sys T B θ l d pb) :
    BatchStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod B pb.batch.preamble :=
  let ⟨t, hw, ht⟩ := h
  ⟨_, t, hw, ht⟩

/-- A valid base extraction with balance in the field is a witness of the plain field statement
with base-field tables. -/
theorem ExtractedFieldPlainBaseBytes.holds
    (h : ExtractedFieldPlainBaseBytes k₀ sys T B θ l d pb) :
    BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B pb.batch.preamble :=
  let ⟨t, hw, ht⟩ := h
  ⟨_, t, hw, ht⟩

theorem ExtractedPlainBaseValidBytes.holds
    (h : ExtractedPlainBaseValidBytes k₀ sys T B θ l d pb) :
    BatchStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod B pb.batch.preamble :=
  h.1.holds

theorem ExtractedFieldPlainBaseValidBytes.holds
    (h : ExtractedFieldPlainBaseValidBytes k₀ sys T B θ l d pb) :
    BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B pb.batch.preamble :=
  h.1.holds

end Holds

/-! ## What acceptance gives -/

section Accept

variable {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
  {B : BatchBounds} {θ : ℝ} {l : Log ByteAns} {G : DomainSep.KeyedInput → Digest} {d : Digest}
  {claimsBytes messagesBytes proofBytes : ByteArray}

/-- `fri_of_verifyBytesPinnedOf`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem fri_of_verifyBytesPinnedOfWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
   
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hacc : P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    sys.fri = P.fri := by
  obtain ⟨-, -, key, sys', -, -, -, hk, hs, hf, -⟩ := Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  rw [hdec] at hk
  cases hk
  rw [hsys] at hs
  cases hs
  exact hf

/-- An accepted batch for a generated key has the FRI parameters of the profile. -/
theorem fri_of_verifyBytesPinnedOf
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    sys.fri = P.fri :=
  fri_of_verifyBytesPinnedOfWith (qlog := Stark.quotientLog) (hdec := hdec) (hsys := hsys)
    (hacc := hacc) ..

/-- `twoAdicBlowup_of_verifyBytesPinnedOf`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem twoAdicBlowup_of_verifyBytesPinnedOfWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
   
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk)
    (hacc : P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    ∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤
        TwoAdicOps.twoAdicity (F := Goldilocks) := by
  obtain ⟨-, -, key, sys', expected, msgs, pb, hk, hs, -, -, -, hb, -, hchk, -, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  rw [hdec] at hk
  cases hk
  rw [hsys] at hs
  cases hs
  have hbo : pinnedBatchOf proofBytes = pb := by simp [pinnedBatchOf, hb]
  rw [hbo]
  simp only [Profile.pinnedBatchCheckOfWith, Bool.and_eq_true] at hchk
  exact twoAdic_of_verifyBatchPinnedWith (qlog := qlog) (sys := sys.withFixedCommit d) hfixed hchk.2

/-- **An accepted batch for a generated key has every trace height, with the blowup, within the
two-adic subgroup of Goldilocks.** -/
theorem twoAdicBlowup_of_verifyBytesPinnedOf
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk)
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    ∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤
        TwoAdicOps.twoAdicity (F := Goldilocks) :=
  twoAdicBlowup_of_verifyBytesPinnedOfWith (qlog := Stark.quotientLog) (hdec := hdec) (hsys := hsys)
    (hfixed := hfixed) (hacc := hacc)

/-- `tuplesBase_selBytes`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem tuplesBase_selBytesWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
   
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    TuplesBase starkModel (pinnedBatchOf proofBytes).batch.preamble
      (selBytes k₀ sys θ l d (pinnedBatchOf proofBytes)) := by
  have hf := fri_of_verifyBytesPinnedOfWith (qlog := qlog) hdec hsys hacc
  refine tuplesBase_pinnedSelect (sys := sys.withFixedCommit d) ?_
    (twoAdicBlowup_of_verifyBytesPinnedOfWith (qlog := qlog) hdec hsys hfixed hacc)
  show 1 < θ * 2 ^ sys.fri.logBlowup
  rw [hf]
  exact hθ

/-- **On an accepted batch, the extracted family has Goldilocks coefficients**, for
`1 < θ * 2 ^ lb`, `lb` the log blowup of the profile. -/
theorem tuplesBase_selBytes
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    TuplesBase starkModel (pinnedBatchOf proofBytes).batch.preamble
      (selBytes k₀ sys θ l d (pinnedBatchOf proofBytes)) :=
  tuplesBase_selBytesWith (qlog := Stark.quotientLog) (hdec := hdec) (hsys := hsys)
    (hfixed := hfixed) (hθ := hθ) (hacc := hacc)

/-- **Event implication, integer balance**: on an accepted batch, for plain zeros, an extracted
family that witnesses the statement (`StatementWitness`) satisfies `ExtractedPlainBaseBytes`. -/
theorem extractedPlainBaseBytes_of_statementWitness
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : StatementWitness starkModel sys T B (pinnedBatchOf proofBytes).batch.preamble
      (selBytes k₀ sys θ l d (pinnedBatchOf proofBytes))) :
    ExtractedPlainBaseBytes k₀ sys T B θ l d (pinnedBatchOf proofBytes) :=
  h.plainTables (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    (tuplesBase_selBytes hdec hsys hfixed hθ hacc) hplainC hT
    (heights_of_verifyBytesPinnedOf hdec hsys hacc)
    (twoAdic_of_verifyBytesPinnedOf hdec hsys hfixed hacc)

/-- `extractedFieldPlainBaseBytes_of_fieldWitness`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem extractedFieldPlainBaseBytes_of_fieldWitnessWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
   
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : FieldWitness starkModel sys T B (pinnedBatchOf proofBytes).batch.preamble
      (selBytes k₀ sys θ l d (pinnedBatchOf proofBytes))) :
    ExtractedFieldPlainBaseBytes k₀ sys T B θ l d (pinnedBatchOf proofBytes) :=
  h.plainTables (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    (tuplesBase_selBytesWith (qlog := qlog) hdec hsys hfixed hθ hacc) hplainC hT
    (heights_of_verifyBytesPinnedOfWith (qlog := qlog) hdec hsys hacc)
    (twoAdic_of_verifyBytesPinnedOfWith (qlog := qlog) hdec hsys hfixed hacc)

/-- **Event implication, balance in the field**: on an accepted batch, for plain zeros, an
extracted family that is a `FieldWitness` satisfies `ExtractedFieldPlainBaseBytes`. -/
theorem extractedFieldPlainBaseBytes_of_fieldWitness
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : FieldWitness starkModel sys T B (pinnedBatchOf proofBytes).batch.preamble
      (selBytes k₀ sys θ l d (pinnedBatchOf proofBytes))) :
    ExtractedFieldPlainBaseBytes k₀ sys T B θ l d (pinnedBatchOf proofBytes) :=
  extractedFieldPlainBaseBytes_of_fieldWitnessWith (qlog := Stark.quotientLog) (hdec := hdec)
    (hsys := hsys) (hfixed := hfixed) (hplainC := hplainC) (hT := hT) (hθ := hθ) (hacc := hacc)
    (h := h) ..

/-- **Event implication, integer balance, with uniqueness**: on an accepted batch, for plain
zeros, `ExtractedValidBytes` implies `ExtractedPlainBaseValidBytes`. -/
theorem extractedPlainBaseValidBytes_of_valid
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : ExtractedValidBytes k₀ sys T B θ l d (pinnedBatchOf proofBytes)) :
    ExtractedPlainBaseValidBytes k₀ sys T B θ l d (pinnedBatchOf proofBytes) :=
  ⟨extractedPlainBaseBytes_of_statementWitness hdec hsys hfixed hplainC hT hθ hacc h.1, h.2⟩

/-- `extractedFieldPlainBaseValidBytes_of_valid`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem extractedFieldPlainBaseValidBytes_of_validWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
   
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : ExtractedValidBytesField k₀ sys T B θ l d (pinnedBatchOf proofBytes)) :
    ExtractedFieldPlainBaseValidBytes k₀ sys T B θ l d (pinnedBatchOf proofBytes) :=
  ⟨(extractedFieldPlainBaseBytes_of_fieldWitnessWith (qlog := qlog)) hdec hsys hfixed hplainC hT hθ hacc h.1, h.2⟩

/-- **Event implication, balance in the field, with uniqueness**: on an accepted batch, for plain
zeros, `ExtractedValidBytesField` implies `ExtractedFieldPlainBaseValidBytes`. -/
theorem extractedFieldPlainBaseValidBytes_of_valid
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true)
    (h : ExtractedValidBytesField k₀ sys T B θ l d (pinnedBatchOf proofBytes)) :
    ExtractedFieldPlainBaseValidBytes k₀ sys T B θ l d (pinnedBatchOf proofBytes) :=
  extractedFieldPlainBaseValidBytes_of_validWith (qlog := Stark.quotientLog) (hdec := hdec)
    (hsys := hsys) (hfixed := hfixed) (hplainC := hplainC) (hT := hT) (hθ := hθ) (hacc := hacc)
    (h := h) ..

end Accept

/-! ## Knowledge soundness with base-field tables -/

/-- **Knowledge soundness of the pinned byte-level verifier for keys generated from fixed traces,
with base-field tables and unique stage-1 tuples**: the hypotheses of
`verifyBytesPinned_knowledge_v6_569_keyed_checked_unique` (binary profiles at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)`, at most 64 bits of commit-phase proof of
work, integer balance check `balanceKeyOk`, statement checks on) and constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts the generated
key with the adversary's output while the family extracted at `θ = 569 / 1024` from the final
byte-level log, the digest of the key and the proof does not satisfy
`ExtractedPlainBaseValidBytes` (base-field tables of its stage-1 projections, equal to `T` on the
fixed columns, every zero vanishing on every row in `ZMod p`, lookup messages balanced over the
integers, and stage-1 tuples the only pinned members of their stage-1 balls) is at most the bound
of `verifyBytesPinned_soundness_v6_569_keyed_checked`, with `N_T = fixedRootQueries`,
`N = pinnedBatchQueries q S`, `M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQ`, `c = S + 11`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.

The key is generated inside the experiment from `T`; the theorem applies to an imported key `k`
exactly when `k = keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_v6_569_keyed_checked_unique hw hck hks
    hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseValidBytes_of_valid hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩) _ _).trans
    (h A adv Q hadv output)⟩

/-- **Knowledge soundness of the pinned byte-level verifier for keys generated from fixed traces,
with base-field tables**: the hypotheses of `verifyBytesPinned_knowledge_v6_569_keyed_checked`
and constraints that pass `Admissible.constraintsPlainOk`. The probability that
`verifyBytesPinnedOf` accepts the generated key with the adversary's output while the stage-1
projections of the family extracted at `θ = 569 / 1024` do not satisfy the plain statement with
base-field tables (`ExtractedPlainBaseBytes`: base-field tables equal to `T` on the fixed columns,
every zero vanishing on every row in `ZMod p`, lookup messages balanced over the integers) is at
most the bound of `verifyBytesPinned_soundness_v6_569_keyed_checked` (as in
`verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base`). The key is generated
inside the experiment from `T`. -/
theorem verifyBytesPinned_knowledge_v6_569_keyed_checked_plain_base {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedPlainBaseBytes k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_v6_569_keyed_checked hw hck hks
    hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseBytes_of_statementWitness hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_baseWith
  {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
   
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_keyed_checked_uniqueWith (qlog := qlog) hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseValidBytes_of_validWith (qlog := qlog) hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of the binary pinned byte-level verifier for
keys generated from fixed traces, with base-field tables and unique stage-1 tuples**: the
hypotheses of `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique` (no `balanceKeyOk`,
no statement checks) and constraints that pass `Admissible.constraintsPlainOk`. The probability
that `verifyBytesPinnedOf` accepts the generated key with the adversary's output while the family
extracted at `θ = 569 / 1024` does not satisfy `ExtractedFieldPlainBaseValidBytes` (base-field
tables of its stage-1 projections, equal to `T` on the fixed columns, every zero vanishing on
every row in `ZMod p`, lookup messages balanced in `Fp3Model`, and stage-1 tuples the only pinned
members of their stage-1 balls) is at most the bound of
`verifyBytesPinned_soundness_v6_569_keyed_checked_field` (as in
`verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base`). The key is generated
inside the experiment from `T`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_baseWith (qlog := Stark.quotientLog)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀) ..

/-- **Knowledge soundness with balance in the field of the binary pinned byte-level verifier for
keys generated from fixed traces, with base-field tables**: the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked` and constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts the generated
key with the adversary's output while the stage-1 projections of the family extracted at
`θ = 569 / 1024` do not satisfy the plain field statement with base-field tables
(`ExtractedFieldPlainBaseBytes`) is at most the bound of
`verifyBytesPinned_soundness_v6_569_keyed_checked_field` (as in
`verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base`). The key is generated
inside the experiment from `T`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_plain_field_base {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseBytes k₀ sys T P.bounds (569 / 1024) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_keyed_checked hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseBytes_of_fieldWitness hdec hsys hfixed hplainC hT hθ hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase
