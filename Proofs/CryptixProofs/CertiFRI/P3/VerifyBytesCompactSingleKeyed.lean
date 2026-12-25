import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleSound
import CryptixProofs.CertiFRI.Exec.Stark.SingleMulti

/-!
# Random-oracle soundness of the compact single-proof verifier for generated keys

The single-proof counterpart of `P3/ByteLinkUnpinnedFixedMulti.lean`,
`P3/VerifyBytesUnpinnedMultiKeyed.lean` and the keyed part of
`P3/VerifyBytesUnpinnedMultiField.lean`. The key is generated inside the experiment from explicit
fixed traces `T`: its commitment is the Merkle root `d` of their low-degree extensions, computed by
byte-level queries, and the adversary is given the bytes of `keyWith k₀ d`; it outputs claims and a
compact single proof, decoded with the compact layout of the template (`compactShape_keyWith`: the
layout does not depend on the commitment).

## The experiment

`byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt`: key generation, then the adversary
on the bytes of the generated key, then the computation `verifyM` of the byte-level check
`fixedSingleCheckOf` (the root check and the single check) on the attempt
`(d, compactSingleOf (keyWith k₀ default).compactShape claims proof)`. Key generation and the
adversary form one byte-level adversary with `fixedRootQueries + Q` queries; the check makes at
most `fixedRootQueries + byteBatchQueries q 1`. The commitment of the key is computed in the leaf
and node domains of the batch, which the single-proof domain shares (`baseHasherOf_v6Single`).

## Main results

* `fixedSingleTranscriptSimulationSqM`: the transcript simulator of the family grammar
  (`UnpinnedWalkSingle.singleGrammarFam`), sound for the ideal verifier of generated keys
  `singleTensorFixedMultiAccepts`, with at most `12` coordinate queries, at most `5` of them
  squeeze coordinates, per byte-level query.
* `verifyCompactSingleBytes_keyed_of_ideal`, `verifyCompactSingleBytes_keyed_field_of_ideal`: the
  byte-level bounds from the ideal-model bounds of the single-proof verifier for generated keys,
  for the events `¬ OneShardStatementHolds` (with the statement checks of the profile) and
  `¬ OneShardStatementHoldsField`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesCompactSingle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness IdealCoords TranscriptSim
  ByteFaithful ChainCoupling Cryptix.CertiFRI.P3.Wire GoldilocksExt3 ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed UnpinnedWalkSingle

/-- The compact layout of a key built from the template does not depend on its commitment. -/
theorem compactShape_keyWith (k₀ : Key) (d : Digest) :
    (keyWith k₀ d).compactShape = (keyWith k₀ default).compactShape :=
  rfl

/-- A key built from the template starts the single-proof transcript as the template does. -/
theorem v6SingleInit_keyWith (k₀ : Key) (d : Digest) :
    v6SingleInit (keyWith k₀ d) = v6SingleInit k₀ := by
  rw [v6SingleInit_eq, v6SingleInit_eq]
  exact v6BatchInit_keyWith k₀ d

/-- The claims of the preamble of a single attempt are its claims. -/
theorem preambleClaims_single (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    Model.preambleClaims a.preamble = a.claims := by
  apply Array.toList_inj.mp
  simp [Model.preambleClaims, SAttemptPruned.preamble]

/-! ## The byte-level check of a generated key -/

section Check

variable (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)

/-- **The byte-level check of an attempt `(d, a)` for a key generated from `T`**: `d` is the root
of the fixed traces under the byte-level hasher of `G`, and the single check of the profile accepts
the claims and the proof `a` for the key `keyWith k₀ d` and its system `sys.withFixedCommit d`. -/
noncomputable def fixedSingleCheckOf (G : DomainSep.KeyedInput → Digest)
    (a : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Bool :=
  (Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) == a.1) &&
    P.singleCheckOf G (keyWith k₀ a.1) (sys.withFixedCommit a.1) a.2.claims a.2.proof

/-- `fixedSingleCheckOf` with the shape check `shapeOkWith qlog`. -/
noncomputable def fixedSingleCheckOfWith (qlog : Stark.Circuit Goldilocks → ℕ) (G : DomainSep.KeyedInput → Digest)
    (a : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Bool :=
  (Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) == a.1) &&
    P.singleCheckOfWith (qlog := qlog) G (keyWith k₀ a.1) (sys.withFixedCommit a.1) a.2.claims a.2.proof

/-- What an accepting run of the check from the log `l`, with no new query, gives: the root of the
fixed traces under every oracle agreeing with `l` is `d`, and the single check accepts with the
log-strict challenger. -/
def FixedAcceptsSingle (l : Log ByteAns)
    (a : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  (∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = a.1) ∧
    StrictAcceptsSingle P (keyWith k₀ a.1) (sys.withFixedCommit a.1) l a.2

/-- `FixedAcceptsSingle` with the shape check `shapeOkWith qlog`. -/
def FixedAcceptsSingleWith (qlog : Stark.Circuit Goldilocks → ℕ) (l : Log ByteAns)
    (a : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  (∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = a.1) ∧
    StrictAcceptsSingleWith (qlog := qlog) P (keyWith k₀ a.1) (sys.withFixedCommit a.1) l a.2

/-- `exists_fixedFaithfulSingle`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem exists_fixedFaithfulSingleWith {qlog : Stark.Circuit Goldilocks → ℕ} (hma : P.multiArity = true) :
    ∃ verifyM : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool,
      ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      ∀ a l, Outcome (verifyM a) l true l → FixedAcceptsSingleWith (qlog := qlog) P k₀ sys T l a := by
  choose vM hv hf using fun d =>
    (exists_faithfulSingleWith (qlog := qlog)) hma (keyWith k₀ d) (sys.withFixedCommit d)
  refine ⟨fun a => (merkleRootComp (byteIface .v6Batch) (fixedMatsF starkModel sys T)).bind
    fun r => if r = a.1 then vM a.1 a.2 else .pure false, ⟨fun a G => ?_, fun a => ?_⟩,
    fun a l h => ?_⟩
  · rw [run_bind, run_merkleRootComp, funHasher_byteIface]
    unfold fixedSingleCheckOfWith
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

/-- **A computation of the byte-level check of a generated key on a single proof**, with at most
`fixedRootQueries + byteBatchQueries q 1` queries, whose accepting runs from a log without new
queries satisfy `FixedAcceptsSingle`. -/
theorem exists_fixedFaithfulSingle (hma : P.multiArity = true) :
    ∃ verifyM : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool,
      ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      ∀ a l, Outcome (verifyM a) l true l → FixedAcceptsSingle P k₀ sys T l a :=
  exists_fixedFaithfulSingleWith (qlog := Stark.quotientLog) (hma := hma) (P := P) (k₀ := k₀) (sys := sys) (T := T)

end Check

/-! ## The transcript simulator -/

section Simulation

variable (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- `fixedSingleSoundM`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fixedSingleSoundMWith {qlog : Stark.Circuit Goldilocks → ℕ} (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a, Reach DigestWords.digestWords .v6Single (singleGrammarFam P k₀ sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (singleGrammarFam P k₀ sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      FixedAcceptsSingleWith (qlog := qlog) P k₀ sys T l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f a = true := by
  intro l st l' L a hr hco hb hb' hacc f hf
  obtain ⟨hroot, hs⟩ := hacc
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  have hR := hroot (mergedOracle (sep := .v6Single) l f) (mergedOracle_agrees l f)
  rw [← baseHasherOf_v6Single, h₁] at hR
  have hs' := hs (mergedOracle (sep := .v6Single) l f) (mergedOracle_agrees l f)
  rw [h₁, h₂, Bool.and_eq_true] at hs'
  obtain ⟨p₁, p₂, p₃⟩ := singleGrammarFam_props P k₀ sys
  have hc : CouplingFacts .v6Single l (singleGrammarFam P k₀ sys) s₀ f :=
    SimCoupling.couplingFacts_of_reach .v6Single (singleGrammarFam P k₀ sys) s₀ p₁ p₂ p₃ hr hco
      hb hb' hf
  unfold singleTensorFixedMultiAcceptsWith
  rw [hR, beq_self_eq_true, Bool.true_and]
  unfold verifyTensorMultiArityPrunedSpongeAcceptsWith verifyTensorMultiArityPrunedAcceptsWith
  exact singleGrammarFam_walkWith (qlog := qlog) (key := k₀) (key' := keyWith k₀ a.1)
    (by rw [v6SingleInit_keyWith]) hNp hfslots hslots s₀
    a.1 hc
    (prunedMmcs (inputHasher GoldilocksExt3.starkModel.toFieldModel (hasherOf (spongeToFS s₀ f))))
    (prunedMmcs (friHasher GoldilocksExt3.starkModel.toFieldModel (hasherOf (spongeToFS s₀ f))))
    a.2.claims a.2.proof (preambleCoveredOk_of_preambleChecks hs'.1) hs'.2

/-- **The transcript simulator of the family grammar is sound for a generated key on a single
proof.** -/
theorem fixedSingleSoundM (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a, Reach DigestWords.digestWords .v6Single (singleGrammarFam P k₀ sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (singleGrammarFam P k₀ sys).initBytes) l →
      ¬ SpongeBad s₀ L →
      FixedAcceptsSingle P k₀ sys T l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        singleTensorFixedMultiAccepts s₀ starkModel sys T f a = true :=
  fixedSingleSoundMWith (qlog := Stark.quotientLog) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (P := P) (k₀ := k₀) (sys := sys) (T := T)

/-- `fixedSingleTranscriptSimulationSqM`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fixedSingleTranscriptSimulationSqMWith {qlog : Stark.Circuit Goldilocks → ℕ} (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
      (z₀ : Digest),
      ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f a) Accepts 12,
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 := by
  obtain ⟨verifyM, hv, hfaith⟩ := (exists_fixedFaithfulSingleWith (qlog := qlog)) P k₀ sys T hma
  exact ⟨verifyM, FixedAcceptsSingleWith (qlog := qlog) P k₀ sys T,
    prefixDigest (singleGrammarFam P k₀ sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Single (singleGrammarFam P k₀ sys) s₀ _ _ _
      ((fixedSingleSoundMWith (qlog := qlog)) P k₀ sys T hNp hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Single _ s₀ s x⟩

/-- **The transcript simulator of the byte-level check of a generated key on a single proof**: a
computation of `fixedSingleCheckOf` with at most `fixedRootQueries + byteBatchQueries q 1`
queries, and a simulator for `singleTensorFixedMultiAccepts` with at most `12` coordinate queries,
at most `5` of them coordinates of squeeze queries, per byte-level query. -/
theorem fixedSingleTranscriptSimulationSqM (hma : P.multiArity = true)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
      (z₀ : Digest),
      ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => singleTensorFixedMultiAccepts s₀ starkModel sys T f a) Accepts 12,
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 :=
  fixedSingleTranscriptSimulationSqMWith (qlog := Stark.quotientLog) (hma := hma) (hNp := hNp) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (P := P) (k₀ := k₀) (sys := sys) (T := T)

end Simulation

/-! ## The executable verifier on a generated key -/

/-- `fixedSingleCheckOf_of_verifyCompactSingleBytesOf`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fixedSingleCheckOf_of_verifyCompactSingleBytesOfWith {qlog : Stark.Circuit Goldilocks → ℕ} (P : Profile) (k₀ : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    (hroot : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = d)
    {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ d)) claimsBytes
      compactBytes = true) :
    fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T G
        (d, compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes) = true ∧
      sys.fri = P.fri ∧
      P.statementAdmitted (sys.withFixedCommit d)
        (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).claims
        #[] = true := by
  obtain ⟨hf, hchk, hst⟩ := (verifyCompactSingleBytesOf_singleCheckWith (qlog := qlog)) (hdec d) (hsys d) hacc
  rw [compactShape_keyWith] at hchk hst
  refine ⟨?_, hf, hst⟩
  unfold fixedSingleCheckOfWith
  rw [hroot, beq_self_eq_true, Bool.true_and]
  exact hchk

/-- **Acceptance by the compact single-proof verifier on the bytes of a generated key** is
acceptance by `fixedSingleCheckOf` against an oracle that hashes the fixed traces to its root, with
the statement checks on the decoded claims, for a template whose keys read back and describe the
members of the family. -/
theorem fixedSingleCheckOf_of_verifyCompactSingleBytesOf (P : Profile) (k₀ : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    (hroot : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = d)
    {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ d)) claimsBytes
      compactBytes = true) :
    fixedSingleCheckOf P k₀ sys T G
        (d, compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes) = true ∧
      sys.fri = P.fri ∧
      P.statementAdmitted (sys.withFixedCommit d)
        (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).claims
        #[] = true :=
  fixedSingleCheckOf_of_verifyCompactSingleBytesOfWith (qlog := Stark.quotientLog) (P := P) (k₀ := k₀) (sys := sys) (T := T) (hdec := hdec) (hsys := hsys) (hroot := hroot) (hacc := hacc)

/-! ## The byte-level theorems -/

/-- **One-shard byte-level soundness of the compact single-proof verifier for generated keys, from
the ideal-model bound.** For a one-shard profile that folds with variable arity, a template key
passing the wire and key checks, and a system passing the numeric check at some list bound `L`:
the byte-level bound of `verifyBytesUnpinnedMulti_keyed_of_ideal` for the compact single-proof
verifier holds whenever the single-proof verifier for keys generated from `T` has the ideal bound
`hideal` (needed only when the FRI parameters of the key are those of the profile). -/
theorem verifyCompactSingleBytes_keyed_of_ideal {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
                CoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                Model.statementOk sys (Model.preambleClaims (attempt out.1).2.preamble)
                  (attempt out.1).2.preamble.messages = true ∧
                ¬ OneShardStatementHolds starkModel sys T P.bounds (attempt out.1).2.preamble)
          (experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
            adv attempt) [] ≤
          (Qs + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  have hN1 : N = ByteQueries.byteBatchQueries sys.fri.numQueries 1 := by
    simp only [N, hshards1]
  have hSQ1 : SQ = shardQueriesPrunedSponge sys P.bounds.toBounds 32 := by
    simp only [SQ, hshards1, one_mul]
  have hc1 : c = 12 := by simp only [c]; omega
  rw [hN1, hSQ1, hc1]
  clear hN1 hSQ1 hc1
  set N₁ := ByteQueries.byteBatchQueries sys.fri.numQueries 1
  set SQ₁ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedSingleTranscriptSimulationSqM (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
      (output p.2).2)
  let E : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop := fun a =>
    Model.statementOk sys (Model.preambleClaims a.2.preamble) a.2.preamble.messages = true ∧
      ¬ OneShardStatementHolds starkModel sys T P.bounds a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2 = true) ∧
        ¬ OneShardStatementHolds starkModel sys T P.bounds
          (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
            (output out.1.2).2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, hadmit⟩ :=
      fixedSingleCheckOf_of_verifyCompactSingleBytesOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, ?_, hbad⟩
    · rw [byteExperiment_accepts hv _ _ hout G hG]
      exact hchk
    · have h := Profile.statementAdmitted_spec hadmit hstmt
      rw [statementOk_withFixedCommit] at h
      show Model.statementOk sys (Model.preambleClaims (attempt out.1).2.preamble) #[] = true
      rw [preambleClaims_single]
      exact h
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false, add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg 12 (NT + N₁) (NT + Q))
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
      (sys.fri.numQueries + 1) 64) ((Digest × A) × Bool) := fun a =>
    experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds (.pure a)
      attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversary k₀ sys T adv)
    hadvK attempt E (fun a => CoveredPruned P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedSingleCheckOf, Bool.and_eq_true] at h
      exact ⟨singleCovered_of_singleCheckOf h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hst, hbad⟩ := hE
    exact ⟨f, hfl, hacc, hcov, hst, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N₁)) + SQ₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **One-shard byte-level soundness of the compact single-proof verifier for generated keys,
with balance in the field, from the ideal-model bound.** As
`verifyCompactSingleBytes_keyed_of_ideal`, with the event `¬ OneShardStatementHoldsField` and no
statement checks of the profile. -/
theorem verifyCompactSingleBytes_keyed_field_of_ideal {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L : ℕ}
    (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                singleTensorFixedMultiAccepts s₀ starkModel sys T f (attempt out.1) = true ∧
                CoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                  (attempt out.1).2.preamble)
          (experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
            adv attempt) [] ≤
          (Qs + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  have hN1 : N = ByteQueries.byteBatchQueries sys.fri.numQueries 1 := by
    simp only [N, hshards1]
  have hSQ1 : SQ = shardQueriesPrunedSponge sys P.bounds.toBounds 32 := by
    simp only [SQ, hshards1, one_mul]
  have hc1 : c = 12 := by simp only [c]; omega
  rw [hN1, hSQ1, hc1]
  clear hN1 hSQ1 hc1
  set N₁ := ByteQueries.byteBatchQueries sys.fri.numQueries 1
  set SQ₁ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero (max 32 (fslotsBound sys 3)) := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedSingleTranscriptSimulationSqM (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) P k₀ sys T hma hNp (le_max_left _ _) le_rfl s₀
  have hdec := decodeKey_keyWith hw hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
      (output p.2).2)
  let E : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop := fun a =>
    ¬ OneShardStatementHoldsField starkModel sys T P.bounds a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2 = true) ∧
        ¬ OneShardStatementHoldsField starkModel sys T P.bounds
          (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
            (output out.1.2).2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperiment k₀ sys T hout G hG
    obtain ⟨hchk, hf, -⟩ :=
      fixedSingleCheckOf_of_verifyCompactSingleBytesOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false, add_assoc]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (hybridLoss_nonneg 12 (NT + N₁) (NT + Q))
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
      (sys.fri.numQueries + 1) 64) ((Digest × A) × Bool) := fun a =>
    experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds (.pure a)
      attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversary k₀ sys T adv)
    hadvK attempt E (fun a => CoveredPruned P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedSingleCheckOf, Bool.and_eq_true] at h
      exact ⟨singleCovered_of_singleCheckOf h.2, hE⟩) cont hcont
  have hideal' := hideal hf (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversary verifyM (keyedAdversary k₀ sys T adv) attempt) attempt := rfl
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans (hideal'.trans ?_))
    le_rfl).trans (le_of_eq (add_assoc _ _ _).symm)
  · obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
    exact ⟨f, hfl, hacc, hcov, hbad⟩
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤ ((5 * ((NT + Q) + (NT + N₁)) + SQ₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- `heights_of_verifyCompactSingleBytesOf`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem heights_of_verifyCompactSingleBytesOfWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = true)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ d)) claimsBytes
      compactBytes = true) :
    ∀ q ∈ shardPairs
        (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  obtain ⟨-, hchk, -⟩ := (verifyCompactSingleBytesOf_singleCheckWith (qlog := qlog)) (hdec d) (hsys d) hacc
  rw [compactShape_keyWith] at hchk
  exact heights_of_singleCheckOfWith (qlog := qlog) (sys := sys.withFixedCommit d) hma hchk

/-- **An accepted compact single proof for a generated key has the heights of the fixed
traces.** -/
theorem heights_of_verifyCompactSingleBytesOf {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = true)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ d)) claimsBytes
      compactBytes = true) :
    ∀ q ∈ shardPairs
        (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
  heights_of_verifyCompactSingleBytesOfWith (qlog := Stark.quotientLog) (hma := hma) (hdec := hdec) (hsys := hsys) (hacc := hacc)

end Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
