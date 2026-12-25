import CryptixProofs.CertiFRI.P3.UnpinnedWalkFamily
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedSound
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedFixed
import CryptixProofs.CertiFRI.Exec.Stark.OneShardFamily

/-!
# The byte-level batch check for a key generated from fixed traces

The counterpart of `P3/ByteLinkPinnedFixed.lean` for the verifier without stage-1 pinning. A key
generated from fixed traces `T` commits to them by the Merkle root `d` of their low-degree
extensions, computed with the oracle; the key is the template `k₀` with that commitment
(`keyWith k₀ d`), and its system is `sys.withFixedCommit d`.

## Main results

* `fixedBatchCheckOf P k₀ sys T`: the byte-level check of an attempt `(d, b)`: `d` is the root of
  the fixed traces under the byte-level hasher, and the batch check of `b` for the key
  `keyWith k₀ d` and the system `sys.withFixedCommit d` accepts.
* `exists_fixedFaithfulBatch`: a computation of it with at most
  `fixedRootQueries + byteBatchQueries q S` queries whose accepting runs from a log without new
  queries satisfy `FixedAcceptsBatch`.
* `fixedBatchTranscriptSimulationSq`: the transcript simulator of the family grammar
  (`P3/UnpinnedWalkFamily.lean`) is sound for `FixedAcceptsBatch` and the ideal verifier for
  generated keys `tensorFixedAccepts` (`Exec/Stark/OneShardFamily.lean`), with at most `S + 11`
  coordinate queries, at most `5` of them squeeze coordinates, per byte-level query.
* `fixedBatchCheckOf_of_verifyBytesOf`: acceptance by `Profile.verifyBytesOf` on the bytes of a
  generated key, against an oracle with that root, is acceptance by `fixedBatchCheckOf`.
-/

namespace Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness IdealCoords TranscriptSim
  ByteFaithful ChainCoupling Cryptix.CertiFRI.P3.Wire GoldilocksExt3 ByteLinkPinnedFixed UnpinnedWalk

/-- The system of the template with the commitment `d` is `sys.withFixedCommit d`. -/
theorem keyWith_toSystem {k₀ : Key} {sys : System Goldilocks Digest}
    (hs : (keyWith k₀ default).toSystem = some sys) (d : Digest) :
    (keyWith k₀ d).toSystem = some (sys.withFixedCommit d) := by
  unfold Key.toSystem Key.buildSystem at hs ⊢
  by_cases h₁ : k₀.params.stage1Pinning = true <;> by_cases h₂ : (k₀.params.capHeight != 0) = true
  all_goals simp only [keyWith, h₁, h₂, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at hs ⊢
  cases hs
  rfl

variable (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)

/-- **The byte-level check of an attempt `(d, b)` for a key generated from `T`**: `d` is the root
of the fixed traces under the byte-level hasher of `G`, and the batch check of the profile accepts
`b` for the key `keyWith k₀ d` and its system `sys.withFixedCommit d`. -/
noncomputable def fixedBatchCheckOf (G : DomainSep.KeyedInput → Digest) (a : Digest × Batch) :
    Bool :=
  (Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) == a.1) &&
    P.batchCheckOf (keyWith k₀ a.1) (sys.withFixedCommit a.1) G a.2

/-- `fixedBatchCheckOf` with the shape check `shapeOkWith qlog`. -/
noncomputable def fixedBatchCheckOfWith (qlog : Stark.Circuit Goldilocks → ℕ) (G : DomainSep.KeyedInput → Digest) (a : Digest × Batch) :
    Bool :=
  (Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) == a.1) &&
    P.batchCheckOfWith (qlog := qlog) (keyWith k₀ a.1) (sys.withFixedCommit a.1) G a.2

/-- What an accepting run of the check from the log `l`, with no new query, gives: the root of the
fixed traces under every oracle agreeing with `l` is `d`, and the batch check accepts with the
log-strict challenger. -/
def FixedAcceptsBatch (l : Log ByteAns) (a : Digest × Batch) : Prop :=
  (∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = a.1) ∧
    StrictAcceptsBatch P (keyWith k₀ a.1) (sys.withFixedCommit a.1) l a.2

/-- `FixedAcceptsBatch` with the shape check `shapeOkWith qlog`. -/
def FixedAcceptsBatchWith (qlog : Stark.Circuit Goldilocks → ℕ) (l : Log ByteAns) (a : Digest × Batch) : Prop :=
  (∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = a.1) ∧
    StrictAcceptsBatchWith (qlog := qlog) P (keyWith k₀ a.1) (sys.withFixedCommit a.1) l a.2

/-- `exists_fixedFaithfulBatch`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem exists_fixedFaithfulBatchWith {qlog : Stark.Circuit Goldilocks → ℕ} :
    ∃ verifyM : Digest × Batch → OracleComp ByteAns Bool,
      ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ a l, Outcome (verifyM a) l true l → FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T l a := by
  choose vM hv hf using fun d => (exists_faithfulBatchWith (qlog := qlog)) P (keyWith k₀ d) (sys.withFixedCommit d)
  refine ⟨fun a => (merkleRootComp (byteIface .v6Batch) (fixedMatsF starkModel sys T)).bind
    fun r => if r = a.1 then vM a.1 a.2 else .pure false, ⟨fun a G => ?_, fun a => ?_⟩,
    fun a l h => ?_⟩
  · rw [run_bind, run_merkleRootComp, funHasher_byteIface]
    unfold fixedBatchCheckOfWith
    by_cases hr : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = a.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), (hv a.1).run_eq, hr, beq_self_eq_true,
        Bool.true_and]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), run_pure, beq_eq_false_iff_ne.mpr hr,
        Bool.false_and]
  · refine (queryBound_keygenRootComp .v6Batch sys T).bind fun r => ?_
    split
    · exact (hv a.1).queryBound a.2
    · trivial
  · obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain rfl : l = l₁ := eq_of_prefix_of_prefix h₁.prefix h₂.prefix
    by_cases hr : r = a.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h₂
      refine ⟨fun G hG => ?_, hf a.1 a.2 l h₂⟩
      rw [← hr]
      exact (outcome_byteMerkleRoot h₁).1 G hG
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at h₂
      exact absurd (outcome_pure.mp h₂).1 (by decide)

/-- **A computation of the byte-level check of a generated key**, with at most
`fixedRootQueries + byteBatchQueries q S` queries, whose accepting runs from a log without new
queries satisfy `FixedAcceptsBatch`. -/
theorem exists_fixedFaithfulBatch :
    ∃ verifyM : Digest × Batch → OracleComp ByteAns Bool,
      ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ a l, Outcome (verifyM a) l true l → FixedAcceptsBatch P k₀ sys T l a :=
  exists_fixedFaithfulBatchWith (qlog := Stark.quotientLog) (P := P) (k₀ := k₀) (sys := sys) (T := T)

/-! ## The transcript simulator -/

section Simulation

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- `fixedBatchSound`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fixedBatchSoundWith {qlog : Stark.Circuit Goldilocks → ℕ} (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a, Reach DigestWords.digestWords .v6Batch
        (unpinnedGrammarFam binaryTail P k₀ sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        tensorFixedAcceptsWith (qlog := qlog) s₀ starkModel sys T f a = true := by
  intro l st l' L a hr hco hb hb' hacc f hf
  obtain ⟨hroot, hs⟩ := hacc
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  have hR := hroot (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁] at hR
  have hs' := hs (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs'
  simp only [Bool.false_eq_true, ↓reduceIte] at hs'
  obtain ⟨p₁, p₂, p₃⟩ := unpinnedGrammarFam_props binaryTail P k₀ sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) p₁ p₂ p₃
    l st l' L f hr hco hb hb' hf
  unfold tensorFixedAcceptsWith
  rw [hR, beq_self_eq_true, Bool.true_and]
  unfold batchTensorPrunedSpongeAcceptsWith batchTensorPrunedAcceptsWith
  exact unpinnedGrammarFam_walkWith (qlog := qlog) k₀ (key' := keyWith k₀ a.1) rfl hNp hfslots hslots s₀ a.1 hc a.2
    hs'.1 _ _ hs'.2

/-- **The transcript simulator of the family grammar is sound for a generated key.** -/
theorem fixedBatchSound (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a, Reach DigestWords.digestWords .v6Batch
        (unpinnedGrammarFam binaryTail P k₀ sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      FixedAcceptsBatch P k₀ sys T l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        tensorFixedAccepts s₀ starkModel sys T f a = true :=
  fixedBatchSoundWith (qlog := Stark.quotientLog) (hma := hma) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (P := P) (k₀ := k₀) (sys := sys) (T := T)

/-- `fixedBatchTranscriptSimulationSq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fixedBatchTranscriptSimulationSqWith {qlog : Stark.Circuit Goldilocks → ℕ} (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × Batch → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × Batch → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => tensorFixedAcceptsWith (qlog := qlog) s₀ starkModel sys T f a) Accepts
        (P.bounds.shards + 11),
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 := by
  obtain ⟨verifyM, hv, hfaith⟩ := (exists_fixedFaithfulBatchWith (qlog := qlog)) P k₀ sys T
  exact ⟨verifyM, FixedAcceptsBatchWith (qlog := qlog) P k₀ sys T,
    prefixDigest (unpinnedGrammarFam binaryTail P k₀ sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Batch (unpinnedGrammarFam binaryTail P k₀ sys) s₀ _ _ _
      ((fixedBatchSoundWith (qlog := qlog)) P k₀ sys T hma hNp hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x⟩

/-- **The transcript simulator of the byte-level check of a generated key**: a computation of
`fixedBatchCheckOf` with at most `fixedRootQueries + byteBatchQueries q S` queries, and a simulator
for `tensorFixedAccepts` with at most `S + 11` coordinate queries, at most `5` of them coordinates
of squeeze queries, per byte-level query. -/
theorem fixedBatchTranscriptSimulationSq (hma : P.multiArity = false)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × Batch → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × Batch → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => tensorFixedAccepts s₀ starkModel sys T f a) Accepts
        (P.bounds.shards + 11),
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 :=
  fixedBatchTranscriptSimulationSqWith (qlog := Stark.quotientLog) (hma := hma) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (P := P) (k₀ := k₀) (sys := sys) (T := T)

end Simulation

/-! ## The executable verifier on a generated key -/

/-- `fixedBatchCheckOf_of_verifyBytesOf`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fixedBatchCheckOf_of_verifyBytesOfWith {qlog : Stark.Circuit Goldilocks → ℕ}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    (hroot : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = d)
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    fixedBatchCheckOfWith (qlog := qlog) P k₀ sys T G (d, batchOf proofBytes) = true ∧
      sys.fri = P.fri ∧ ∃ expected msgs,
        decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs ∧
        batchClaims (batchOf proofBytes) = expected ∧
        (batchOf proofBytes).preamble.messages = msgs ∧
        P.statementAdmitted (sys.withFixedCommit d) expected msgs = true := by
  obtain ⟨-, key, sys', expected, msgs, b, hk, hs, hf, hc, hm, hb, -, hchk, hcl, hml, hadm⟩ :=
    (Profile.verifyBytesOf_batchCheckWith (qlog := qlog)) hacc
  rw [hdec] at hk
  cases hk
  rw [hsys] at hs
  cases hs
  have hbo : batchOf proofBytes = b := by simp [batchOf, hb]
  rw [hbo]
  refine ⟨?_, hf, expected, msgs, hc, hm, hcl, hml, hadm⟩
  unfold fixedBatchCheckOfWith
  rw [hroot, beq_self_eq_true, Bool.true_and]
  exact hchk

/-- **Acceptance by the byte-level verifier on the bytes of a generated key** is acceptance by
`fixedBatchCheckOf` against an oracle that hashes the fixed traces to its root, with the decoded
statement, for a template whose keys read back and describe the members of the family. -/
theorem fixedBatchCheckOf_of_verifyBytesOf
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    (hroot : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = d)
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    fixedBatchCheckOf P k₀ sys T G (d, batchOf proofBytes) = true ∧
      sys.fri = P.fri ∧ ∃ expected msgs,
        decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs ∧
        batchClaims (batchOf proofBytes) = expected ∧
        (batchOf proofBytes).preamble.messages = msgs ∧
        P.statementAdmitted (sys.withFixedCommit d) expected msgs = true :=
  fixedBatchCheckOf_of_verifyBytesOfWith (qlog := Stark.quotientLog) (hdec := hdec) (hsys := hsys) (hroot := hroot) (hacc := hacc) (P := P) (k₀ := k₀) (sys := sys) (T := T)

end Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed
