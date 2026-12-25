import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseNoFixed
import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinnedBase

/-!
# Straight-line extraction for keys without fixed traces, with base-field tables

The byte-level extractor for a key `k` without fixed traces (`extractBytesKey`,
`P3/VerifyBytesPinnedExtractNoFixed.lean`) selects, at every pair (shard, active circuit), a
member of the Johnson ball of the pair under the base-field rows committed in the byte-level log,
or `0` (`selKey`, a `pinnedSelect`). On an accepted batch every trace height, with the blowup,
lies within the two-adic subgroup of Goldilocks, so for `1 < θ * 2 ^ lb` (`569 / 1024 · 4`,
`77 / 256 · 16`, `37 / 128 · 16`) the extracted family has Goldilocks coefficients
(`tuplesBase_pinnedSelect`), with no probabilistic argument. For keys whose constraints pass
`Admissible.constraintsPlainOk`, the stage-1 projections of a field witness of base-field tuples
have base-field tables of their main columns on which every zero vanishes on every row in
`GoldilocksField = ZMod p`; with the integer balance check and the statement checks, their lookup
messages are balanced over the integers.

## Validity of the extracted family

`ExtractedFieldPlainBaseBytesKey` and `ExtractedPlainBaseBytesKey` say that the stage-1
projections of the extracted family satisfy `FieldWitnessPlain`, respectively `PlainWitness`, for
the empty fixed traces, and have base-field tables (`StageOneTables`): the bodies of
`BatchStatementHoldsFieldPlainBase` and `BatchStatementHoldsPlainBase`. The `Valid` forms add
`StageOneUnique`.

## Event implications

On an accepted batch, `ExtractedValidBytesKeyField` (and `FieldWitness` of the extracted family)
implies the base forms (`extractedFieldPlainBaseValidBytesKey_of_valid`,
`extractedPlainBaseValidBytesKey_of_valid` and the non-unique forms). The knowledge theorems below
are the theorems of `P3/VerifyBytesPinnedExtractNoFixed.lean` composed with these implications:
the same hypotheses and bounds, plus `constraintsPlainOk`, and, for integer balance,
`balanceKeyOk` and the statement checks of the profile. The soundness theorems for the 8-ary
presets follow from the knowledge theorems, since a valid base extraction is a witness of the
base statement (`ExtractedFieldPlainBaseBytesKey.holds`, `ExtractedPlainBaseBytesKey.holds`).

## Main results

* `ExtractedFieldPlainBaseBytesKey`, `ExtractedPlainBaseBytesKey`,
  `ExtractedFieldPlainBaseValidBytesKey`, `ExtractedPlainBaseValidBytesKey`, and their `holds`.
* `tuplesBase_selKey`: on an accepted batch the extracted family has Goldilocks coefficients.
* `extractedFieldPlainBaseValidBytesKey_of_valid`, `extractedPlainBaseValidBytesKey_of_valid`,
  `extractedFieldPlainBaseBytesKey_of_fieldWitness`, `extractedPlainBaseBytesKey_of_fieldWitness`:
  the event implications.
* `verifyBytesPinned_knowledgeField_X_noFixed_unique_plain_field_base`,
  `verifyBytesPinned_knowledgeField_X_noFixed_plain_field_base`, for `X` one of `v6_569`,
  `ep1Balanced`, `ep1UltraZk`: balance in the field.
* `verifyBytesPinned_knowledge_{v6_569,ep1Balanced,ep1UltraZk}_noFixed_unique_plain_base`,
  `verifyBytesPinned_knowledge_{v6_569,ep1Balanced,ep1UltraZk}_noFixed_plain_base`: integer
  balance.
* `verifyBytesPinned_soundness_{ep1Balanced,ep1UltraZk}_noFixed_plain_field_base`,
  `verifyBytesPinned_soundness_{ep1Balanced,ep1UltraZk}_noFixed_plain_base`: soundness of the
  8-ary pinned verifier for keys without fixed traces, with base-field tables.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteFaithful IdealCoords TranscriptSim ExtractWords CommitOutputs ChainCoupling
  VerifyBytesPinnedExtract VerifyBytesPinnedNoFixed PinnedWalk VerifyBytesPinnedExtractNoFixed
open Polynomial

/-! ## Validity of the extracted family -/

/-- **The stage-1 projections of the extracted family satisfy the plain field statement with
base-field tables** for the empty fixed traces: `FieldWitnessPlain` and `StageOneTables`, the body
of `BatchStatementHoldsFieldPlainBase`. -/
def ExtractedFieldPlainBaseBytesKey (k : Key) (sys : System Goldilocks Digest) (B : BatchBounds)
    (θ : ℝ) (l : Log ByteAns) (pb : PinnedBatch) : Prop :=
  ∃ t, FieldWitnessPlain starkModel sys (emptyTrace sys) B pb.batch.preamble
      (fun h p => projTuple1 _ (selKey k sys θ l pb h p)) ∧
    StageOneTables starkModel sys (emptyTrace sys) Goldilocks.toZMod pb.batch.preamble
      (fun h p => projTuple1 _ (selKey k sys θ l pb h p)) t

/-- **The stage-1 projections of the extracted family satisfy the plain statement with base-field
tables** for the empty fixed traces: `PlainWitness` (integer lookup balance) and
`StageOneTables`, the body of `BatchStatementHoldsPlainBase`. -/
def ExtractedPlainBaseBytesKey (k : Key) (sys : System Goldilocks Digest) (B : BatchBounds)
    (θ : ℝ) (l : Log ByteAns) (pb : PinnedBatch) : Prop :=
  ∃ t, PlainWitness starkModel sys (emptyTrace sys) B pb.batch.preamble
      (fun h p => projTuple1 _ (selKey k sys θ l pb h p)) ∧
    StageOneTables starkModel sys (emptyTrace sys) Goldilocks.toZMod pb.batch.preamble
      (fun h p => projTuple1 _ (selKey k sys θ l pb h p)) t

/-- **The extracted family is valid with base-field tables and balance in the field**:
`ExtractedFieldPlainBaseBytesKey`, and its stage-1 tuples are the only members of their stage-1
balls under the committed rows of the byte-level log that take the pinned values at the `z₀`
read off it (`StageOneUnique`). -/
def ExtractedFieldPlainBaseValidBytesKey (k : Key) (sys : System Goldilocks Digest)
    (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (pb : PinnedBatch) : Prop :=
  ExtractedFieldPlainBaseBytesKey k sys B θ l pb ∧
    StageOneUnique starkModel sys θ (rowsKey sys l) pb.batch.preamble
      (starkModel.ext.toModel (byteChalsKey k sys l pb).1) (batchPinVals starkModel pb.pinned)
      (selKey k sys θ l pb)

/-- **The extracted family is valid with base-field tables**: `ExtractedPlainBaseBytesKey` and
`StageOneUnique`. -/
def ExtractedPlainBaseValidBytesKey (k : Key) (sys : System Goldilocks Digest)
    (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (pb : PinnedBatch) : Prop :=
  ExtractedPlainBaseBytesKey k sys B θ l pb ∧
    StageOneUnique starkModel sys θ (rowsKey sys l) pb.batch.preamble
      (starkModel.ext.toModel (byteChalsKey k sys l pb).1) (batchPinVals starkModel pb.pinned)
      (selKey k sys θ l pb)

section Holds

variable {k : Key} {sys : System Goldilocks Digest} {B : BatchBounds} {θ : ℝ} {l : Log ByteAns}
  {pb : PinnedBatch}

/-- A valid base extraction with balance in the field is a witness of the plain field statement
with base-field tables. -/
theorem ExtractedFieldPlainBaseBytesKey.holds (h : ExtractedFieldPlainBaseBytesKey k sys B θ l pb) :
    BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod B
      pb.batch.preamble :=
  let ⟨t, hw, ht⟩ := h
  ⟨_, t, hw, ht⟩

/-- A valid base extraction is a witness of the plain statement with base-field tables. -/
theorem ExtractedPlainBaseBytesKey.holds (h : ExtractedPlainBaseBytesKey k sys B θ l pb) :
    BatchStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod B
      pb.batch.preamble :=
  let ⟨t, hw, ht⟩ := h
  ⟨_, t, hw, ht⟩

theorem ExtractedFieldPlainBaseValidBytesKey.holds
    (h : ExtractedFieldPlainBaseValidBytesKey k sys B θ l pb) :
    BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod B
      pb.batch.preamble :=
  h.1.holds

theorem ExtractedPlainBaseValidBytesKey.holds (h : ExtractedPlainBaseValidBytesKey k sys B θ l pb) :
    BatchStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod B
      pb.batch.preamble :=
  h.1.holds

end Holds

/-! ## What acceptance gives -/

section Accept

variable {P : Profile} {k : Key} {sys : System Goldilocks Digest} {B : BatchBounds} {θ : ℝ}
  {l : Log ByteAns} {G : DomainSep.KeyedInput → Digest} {cl ms proofBytes : ByteArray}

/-- An accepted batch for a key has the FRI parameters of the profile. -/
theorem fri_of_verifyBytesPinnedOf_key (hdec : decodeKey (encodeKey k) = some k)
    (hks : k.toPinnedSystem = some sys)
    (hacc : P.verifyBytesPinnedOf G (encodeKey k) cl ms proofBytes = true) :
    sys.fri = P.fri := by
  obtain ⟨-, -, key', sys', -, -, -, hk', hs', hf, -⟩ := Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  exact hf

/-- **An accepted batch for a key has the heights of the fixed traces**, read off the shape check
of the pinned verifier. -/
theorem heights_of_verifyBytesPinnedOf_key (hdec : decodeKey (encodeKey k) = some k)
    (hks : k.toPinnedSystem = some sys)
    (hacc : P.verifyBytesPinnedOf G (encodeKey k) cl ms proofBytes = true) :
    ∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf proofBytes = pb := by simp [pinnedBatchOf, hb]
  rw [hbo]
  exact heights_of_pinnedBatchCheckOf hchk

/-- **On an accepted batch, the extracted family has Goldilocks coefficients**, for
`1 < θ * 2 ^ lb`, `lb` the log blowup of the profile. -/
theorem tuplesBase_selKey (hdec : decodeKey (encodeKey k) = some k)
    (hks : k.toPinnedSystem = some sys) (hfixed : sys.FixedOk)
    (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOf G (encodeKey k) cl ms proofBytes = true) :
    TuplesBase starkModel (pinnedBatchOf proofBytes).batch.preamble
      (selKey k sys θ l (pinnedBatchOf proofBytes)) := by
  unfold selKey rowsKey
  refine tuplesBase_pinnedSelect ?_ (twoAdic_of_verifyBytesPinnedOf_key hdec hks hfixed hacc)
  rw [fri_of_verifyBytesPinnedOf_key hdec hks hacc]
  exact hθ

/-- **Event implication, balance in the field**: on an accepted batch, for plain zeros, an
extracted family that is a `FieldWitness` for the empty fixed traces satisfies
`ExtractedFieldPlainBaseBytesKey`. -/
theorem extractedFieldPlainBaseBytesKey_of_fieldWitness (hw : k.wireOk = true)
    (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hfixed : sys.FixedOk)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOf G (encodeKey k) cl ms proofBytes = true)
    (h : FieldWitness starkModel sys (emptyTrace sys) B (pinnedBatchOf proofBytes).batch.preamble
      (selKey k sys θ l (pinnedBatchOf proofBytes))) :
    ExtractedFieldPlainBaseBytesKey k sys B θ l (pinnedBatchOf proofBytes) := by
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have htwo := twoAdic_of_verifyBytesPinnedOf_key hdec hks hfixed hacc
  exact h.plainTables (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    (tuplesBase_selKey hdec hks hfixed hθ hacc) hplainC (fixedTraceOk_emptyTrace_of_key hw hks hnf)
    (heights_of_verifyBytesPinnedOf_key hdec hks hacc) fun q hq => by have := htwo q hq; omega

/-- **Event implication, integer balance**: on an accepted batch, for plain zeros, with the
integer balance check of the key and the statement checks of the profile, an extracted family
that is a `FieldWitness` for the empty fixed traces satisfies `ExtractedPlainBaseBytesKey`. -/
theorem extractedPlainBaseBytesKey_of_fieldWitness (hw : k.wireOk = true)
    (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hfixed : sys.FixedOk)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOf G (encodeKey k) cl ms proofBytes = true)
    (h : FieldWitness starkModel sys (emptyTrace sys) B (pinnedBatchOf proofBytes).batch.preamble
      (selKey k sys θ l (pinnedBatchOf proofBytes))) :
    ExtractedPlainBaseBytesKey k sys B θ l (pinnedBatchOf proofBytes) := by
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have htwo := twoAdic_of_verifyBytesPinnedOf_key hdec hks hfixed hacc
  have := fp3Model_charP
  exact h.plainTablesInt (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
    (tuplesBase_selKey hdec hks hfixed hθ hacc) hkey
    (statementOk_of_verifyBytesPinnedOf_key hdec hks hstmt hacc) hplainC
    (fixedTraceOk_emptyTrace_of_key hw hks hnf)
    (heights_of_verifyBytesPinnedOf_key hdec hks hacc) fun q hq => by have := htwo q hq; omega

/-- **Event implication, balance in the field, with uniqueness**: on an accepted batch, for plain
zeros, `ExtractedValidBytesKeyField` implies `ExtractedFieldPlainBaseValidBytesKey`. -/
theorem extractedFieldPlainBaseValidBytesKey_of_valid (hw : k.wireOk = true)
    (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hfixed : sys.FixedOk)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOf G (encodeKey k) cl ms proofBytes = true)
    (h : ExtractedValidBytesKeyField k sys B θ l (pinnedBatchOf proofBytes)) :
    ExtractedFieldPlainBaseValidBytesKey k sys B θ l (pinnedBatchOf proofBytes) :=
  ⟨extractedFieldPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hplainC hθ hacc h.1, h.2⟩

/-- **Event implication, integer balance, with uniqueness**: on an accepted batch, for plain
zeros, with the integer balance check and the statement checks, `ExtractedValidBytesKeyField`
implies `ExtractedPlainBaseValidBytesKey`. -/
theorem extractedPlainBaseValidBytesKey_of_valid (hw : k.wireOk = true)
    (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hfixed : sys.FixedOk)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hacc : P.verifyBytesPinnedOf G (encodeKey k) cl ms proofBytes = true)
    (h : ExtractedValidBytesKeyField k sys B θ l (pinnedBatchOf proofBytes)) :
    ExtractedPlainBaseValidBytesKey k sys B θ l (pinnedBatchOf proofBytes) :=
  ⟨extractedPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hkey hstmt hplainC hθ hacc
    h.1, h.2⟩

end Accept

/-! ## Knowledge soundness and soundness with base-field tables -/

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for a key without
fixed traces, with base-field tables and unique stage-1 tuples, at binary profiles at `(logBlowup 2,
≥ 128 queries, query proof of work 20)` with at most 64 bits of commit-phase proof of work.** The
hypotheses of `verifyBytesPinned_knowledgeField_v6_569_noFixed_unique`, constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts `k` with the
adversary's output while the family extracted at `θ = 569 / 1024` from the final byte-level log and
the proof does not satisfy `ExtractedFieldPlainBaseValidBytesKey` (base-field tables of the main
columns of its stage-1 projections, every zero vanishing on every row in `ZMod p`, lookup messages
balanced in `Fp3Model`, and its stage-1 tuples the only pinned members of their stage-1 balls) is at
most the bound of `verifyBytesPinned_knowledgeField_v6_569_noFixed_unique`, `(5 (Q + N) + SQ) / 2 ^
128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q
+ N) + 1) / 2 ^ 257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S + 11`. The key
commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesKey k sys P.bounds (569 / 1024) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_unique
    hw hck hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for a key without
fixed traces, with base-field tables, at binary profiles at `(logBlowup 2, ≥ 128 queries, query
proof of work 20)` with at most 64 bits of commit-phase proof of work.** The hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_noFixed`, constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts `k` with the
adversary's output while the family extracted at `θ = 569 / 1024` from the final byte-level log and
the proof does not satisfy `ExtractedFieldPlainBaseBytesKey` (base-field tables of the main columns
of its stage-1 projections, every zero vanishing on every row in `ZMod p`, lookup messages balanced
in `Fp3Model`) is at most the bound of `verifyBytesPinned_knowledgeField_v6_569_noFixed`, `(5 (Q +
N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c
(Q + N) (c (Q + N) + 1) / 2 ^ 257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S +
11`. The key commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseBytesKey k sys P.bounds (569 / 1024) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed
    hw hck hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for a key without fixed traces, with
base-field tables and unique stage-1 tuples, at binary profiles at `(logBlowup 2, ≥ 128 queries,
query proof of work 20)` with at most 64 bits of commit-phase proof of work.** The hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_noFixed_unique`, the integer balance check `balanceKeyOk`,
the statement checks of the profile and constraints that pass `Admissible.constraintsPlainOk`. The
probability that `verifyBytesPinnedOf` accepts `k` with the adversary's output while the family
extracted at `θ = 569 / 1024` from the final byte-level log and the proof does not satisfy
`ExtractedPlainBaseValidBytesKey` (base-field tables of the main columns of its stage-1 projections,
every zero vanishing on every row in `ZMod p`, lookup messages balanced over the integers, and its
stage-1 tuples the only pinned members of their stage-1 balls) is at most the bound of
`verifyBytesPinned_knowledgeField_v6_569_noFixed_unique`, `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N)
+ SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^
257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S + 11`. The key commits to no fixed
trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledge_v6_569_noFixed_unique_plain_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesKey k sys P.bounds (569 / 1024) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed_unique
    hw hck hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for a key without fixed traces, with
base-field tables, at binary profiles at `(logBlowup 2, ≥ 128 queries, query proof of work 20)` with
at most 64 bits of commit-phase proof of work.** The hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_noFixed`, the integer balance check `balanceKeyOk`, the
statement checks of the profile and constraints that pass `Admissible.constraintsPlainOk`. The
probability that `verifyBytesPinnedOf` accepts `k` with the adversary's output while the family
extracted at `θ = 569 / 1024` from the final byte-level log and the proof does not satisfy
`ExtractedPlainBaseBytesKey` (base-field tables of the main columns of its stage-1 projections,
every zero vanishing on every row in `ZMod p`, lookup messages balanced over the integers) is at
most the bound of `verifyBytesPinned_knowledgeField_v6_569_noFixed`, `(5 (Q + N) + SQ) / 2 ^ 128 + 3
(c (Q + N) + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) +
1) / 2 ^ 257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S + 11`. The key commits to
no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledge_v6_569_noFixed_plain_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseBytesKey k sys P.bounds (569 / 1024) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_noFixed
    hw hck hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hθ : 1 < (569 / 1024 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hbl]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for a key without
fixed traces, with base-field tables and unique stage-1 tuples, at the `EP1` preset
`FriParams.compact400KBBalanced` (`logBlowup 4`, `58` queries, query proof of work `28`, arity up to
`8`).** The hypotheses of `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique`, constraints
that pass `Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts `k`
with the adversary's output while the family extracted at `θ = 77 / 256` from the final byte-level
log and the proof does not satisfy `ExtractedFieldPlainBaseValidBytesKey` (base-field tables of the
main columns of its stage-1 projections, every zero vanishing on every row in `ZMod p`, lookup
messages balanced in `Fp3Model`, and its stage-1 tuples the only pinned members of their stage-1
balls) is at most the bound of `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique`, `(5 (Q
+ N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 +
c (Q + N) (c (Q + N) + 1) / 2 ^ 257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S +
11`. The key commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_plain_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesKey k sys P.bounds (77 / 256) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for a key without
fixed traces, with base-field tables, at the `EP1` preset `FriParams.compact400KBBalanced`
(`logBlowup 4`, `58` queries, query proof of work `28`, arity up to `8`).** The hypotheses of
`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed`, constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts `k` with the
adversary's output while the family extracted at `θ = 77 / 256` from the final byte-level log and
the proof does not satisfy `ExtractedFieldPlainBaseBytesKey` (base-field tables of the main columns
of its stage-1 projections, every zero vanishing on every row in `ZMod p`, lookup messages balanced
in `Fp3Model`) is at most the bound of `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed`, `(5
(Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^
256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`, `c
= S + 11`. The key commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseBytesKey k sys P.bounds (77 / 256) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for a key without fixed traces, with
base-field tables and unique stage-1 tuples, at the `EP1` preset `FriParams.compact400KBBalanced`
(`logBlowup 4`, `58` queries, query proof of work `28`, arity up to `8`).** The hypotheses of
`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique`, the integer balance check
`balanceKeyOk`, the statement checks of the profile and constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts `k` with the
adversary's output while the family extracted at `θ = 77 / 256` from the final byte-level log and
the proof does not satisfy `ExtractedPlainBaseValidBytesKey` (base-field tables of the main columns
of its stage-1 projections, every zero vanishing on every row in `ZMod p`, lookup messages balanced
over the integers, and its stage-1 tuples the only pinned members of their stage-1 balls) is at most
the bound of `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique`, `(5 (Q + N) + SQ) / 2 ^
128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q
+ N) + 1) / 2 ^ 257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S + 11`. The key
commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_noFixed_unique_plain_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesKey k sys P.bounds (77 / 256) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for a key without fixed traces, with
base-field tables, at the `EP1` preset `FriParams.compact400KBBalanced` (`logBlowup 4`, `58`
queries, query proof of work `28`, arity up to `8`).** The hypotheses of
`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed`, the integer balance check `balanceKeyOk`,
the statement checks of the profile and constraints that pass `Admissible.constraintsPlainOk`. The
probability that `verifyBytesPinnedOf` accepts `k` with the adversary's output while the family
extracted at `θ = 77 / 256` from the final byte-level log and the proof does not satisfy
`ExtractedPlainBaseBytesKey` (base-field tables of the main columns of its stage-1 projections,
every zero vanishing on every row in `ZMod p`, lookup messages balanced over the integers) is at
most the bound of `verifyBytesPinned_knowledgeField_ep1Balanced_noFixed`, `(5 (Q + N) + SQ) / 2 ^
128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q
+ N) + 1) / 2 ^ 257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S + 11`. The key
commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseBytesKey k sys P.bounds (77 / 256) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (77 / 256 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for a key without fixed traces, with
every constraint enforced on every row of base-field tables, at the `EP1` preset
`FriParams.compact400KBBalanced` (`logBlowup 4`, `58` queries, query proof of work `28`, arity up to
`8`)**: the hypotheses and the bound of
`verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base`, on the event that an
accepted batch fails `BatchStatementHoldsFieldPlainBase` for the empty fixed traces. Outside that
event there are, for every pair (shard, active circuit), a table `row → column → Goldilocks` of its
main columns on every row of which every zero of the circuit vanishes in `ZMod p`, and stage-1
tuples of Goldilocks coefficients taking the values of the tables on the rows, with lookup messages
balanced in `Fp3Model`. The bound: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 +
((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`, `N =
pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S + 11`. The key commits to no fixed trace, and the
adversary receives its bytes. -/
theorem verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base
    hw hck hks hnf hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.holds⟩) _ _).trans (h A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for a key without fixed traces, with
every constraint enforced on every row of base-field tables, at the `EP1` preset
`FriParams.compact400KBBalanced` (`logBlowup 4`, `58` queries, query proof of work `28`, arity up to
`8`)**: the hypotheses and the bound of
`verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base`, on the event that an accepted batch
fails `BatchStatementHoldsPlainBase` for the empty fixed traces. Outside that event there are, for
every pair (shard, active circuit), a table `row → column → Goldilocks` of its main columns on every
row of which every zero of the circuit vanishes in `ZMod p`, and stage-1 tuples of Goldilocks
coefficients taking the values of the tables on the rows, with lookup messages balanced message by
message over the integers. The bound: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`, `N =
pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S + 11`. The key commits to no fixed trace, and the
adversary receives its bytes. -/
theorem verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base
    hw hck hks hnf hfri hadm hpinOk hmainOk hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.holds⟩) _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for a key without
fixed traces, with base-field tables and unique stage-1 tuples, at the FRI parameters of the `EP1`
preset `FriParams.ultraCompact400KBZk` (`logBlowup 4`, `55` queries, query proof of work `30`, arity
up to `8`), non-hiding proof shape.** The hypotheses of
`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique`, constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts `k` with the
adversary's output while the family extracted at `θ = 37 / 128` from the final byte-level log and
the proof does not satisfy `ExtractedFieldPlainBaseValidBytesKey` (base-field tables of the main
columns of its stage-1 projections, every zero vanishing on every row in `ZMod p`, lookup messages
balanced in `Fp3Model`, and its stage-1 tuples the only pinned members of their stage-1 balls) is at
most the bound of `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique`, `(5 (Q + N) + SQ) /
2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c
(Q + N) + 1) / 2 ^ 257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S + 11`. The key
commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_plain_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytesKey k sys P.bounds (37 / 128) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness with balance in the field of `Profile.verifyBytesPinned` for a key without
fixed traces, with base-field tables, at the FRI parameters of the `EP1` preset
`FriParams.ultraCompact400KBZk` (`logBlowup 4`, `55` queries, query proof of work `30`, arity up to
`8`), non-hiding proof shape.** The hypotheses of
`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed`, constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts `k` with the
adversary's output while the family extracted at `θ = 37 / 128` from the final byte-level log and
the proof does not satisfy `ExtractedFieldPlainBaseBytesKey` (base-field tables of the main columns
of its stage-1 projections, every zero vanishing on every row in `ZMod p`, lookup messages balanced
in `Fp3Model`) is at most the bound of `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed`, `(5 (Q
+ N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 +
c (Q + N) (c (Q + N) + 1) / 2 ^ 257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S +
11`. The key commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseBytesKey k sys P.bounds (37 / 128) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedFieldPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for a key without fixed traces, with
base-field tables and unique stage-1 tuples, at the FRI parameters of the `EP1` preset
`FriParams.ultraCompact400KBZk` (`logBlowup 4`, `55` queries, query proof of work `30`, arity up to
`8`), non-hiding proof shape.** The hypotheses of
`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique`, the integer balance check
`balanceKeyOk`, the statement checks of the profile and constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts `k` with the
adversary's output while the family extracted at `θ = 37 / 128` from the final byte-level log and
the proof does not satisfy `ExtractedPlainBaseValidBytesKey` (base-field tables of the main columns
of its stage-1 projections, every zero vanishing on every row in `ZMod p`, lookup messages balanced
over the integers, and its stage-1 tuples the only pinned members of their stage-1 balls) is at most
the bound of `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique`, `(5 (Q + N) + SQ) / 2 ^
128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q
+ N) + 1) / 2 ^ 257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S + 11`. The key
commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_noFixed_unique_plain_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseValidBytesKey k sys P.bounds (37 / 128) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseValidBytesKey_of_valid hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Knowledge soundness of `Profile.verifyBytesPinned` for a key without fixed traces, with
base-field tables, at the FRI parameters of the `EP1` preset `FriParams.ultraCompact400KBZk`
(`logBlowup 4`, `55` queries, query proof of work `30`, arity up to `8`), non-hiding proof shape.**
The hypotheses of `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed`, the integer balance check
`balanceKeyOk`, the statement checks of the profile and constraints that pass
`Admissible.constraintsPlainOk`. The probability that `verifyBytesPinnedOf` accepts `k` with the
adversary's output while the family extracted at `θ = 37 / 128` from the final byte-level log and
the proof does not satisfy `ExtractedPlainBaseBytesKey` (base-field tables of the main columns of
its stage-1 projections, every zero vanishing on every row in `ZMod p`, lookup messages balanced
over the integers) is at most the bound of `verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed`,
`(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 + ((Q + N)(Q + N - 1) + (Q + N)) / 2
^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257` with `N = pinnedBatchQueries q S`, `SQ = S · shardQ`,
`c = S + 11`. The key commits to no fixed trace, and the adversary receives its bytes. -/
theorem verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedPlainBaseBytesKey k sys P.bounds (37 / 128) l
                (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed
    hw hck hks hnf hfri hadm hpinOk hmainOk s₀
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hlb : P.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hθ : 1 < (37 / 128 : ℝ) * 2 ^ P.fri.logBlowup := by rw [hlb]; norm_num
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot (hacc.elim fun _ hG =>
      extractedPlainBaseBytesKey_of_fieldWitness hw hck hks hnf hfixed hkey hstmt hplainC hθ
        hG.2 hv')⟩)
      _ _).trans (h A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for a key without fixed traces, with
every constraint enforced on every row of base-field tables, at the FRI parameters of the `EP1`
preset `FriParams.ultraCompact400KBZk` (`logBlowup 4`, `55` queries, query proof of work `30`, arity
up to `8`), non-hiding proof shape**: the hypotheses and the bound of
`verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base`, on the event that an
accepted batch fails `BatchStatementHoldsFieldPlainBase` for the empty fixed traces. Outside that
event there are, for every pair (shard, active circuit), a table `row → column → Goldilocks` of its
main columns on every row of which every zero of the circuit vanishes in `ZMod p`, and stage-1
tuples of Goldilocks coefficients taking the values of the tables on the rows, with lookup messages
balanced in `Fp3Model`. The bound: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257 +
((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`, `N =
pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S + 11`. The key commits to no fixed trace, and the
adversary receives its bytes. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base
    hw hck hks hnf hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.holds⟩) _ _).trans (h A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for a key without fixed traces, with
every constraint enforced on every row of base-field tables, at the FRI parameters of the `EP1`
preset `FriParams.ultraCompact400KBZk` (`logBlowup 4`, `55` queries, query proof of work `30`, arity
up to `8`), non-hiding proof shape**: the hypotheses and the bound of
`verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base`, on the event that an accepted batch
fails `BatchStatementHoldsPlainBase` for the empty fixed traces. Outside that event there are, for
every pair (shard, active circuit), a table `row → column → Goldilocks` of its main columns on every
row of which every zero of the circuit vanishes in `ZMod p`, and stage-1 tuples of Goldilocks
coefficients taking the values of the tables on the rows, with lookup messages balanced message by
message over the integers. The bound: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`, `N =
pinnedBatchQueries q S`, `SQ = S · shardQ`, `c = S + 11`. The key commits to no fixed trace, and the
adversary receives its bytes. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_base
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base
    hw hck hks hnf hfri hadm hpinOk hmainOk hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.holds⟩) _ _).trans (h A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase
