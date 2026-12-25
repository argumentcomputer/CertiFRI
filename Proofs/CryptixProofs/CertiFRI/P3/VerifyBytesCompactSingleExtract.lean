import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardWeakSingle
import CryptixProofs.CertiFRI.P3.BitsDischarge
import CryptixProofs.CertiFRI.P3.CompactWeak
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractBaseTight
import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleBaseTight
import CryptixProofs.CertiFRI.P3.KeyChecksCompactSingle

/-!
# Straight-line byte-level knowledge soundness of `Profile.verifyCompactSingleBytes` and `Profile.verifyCompactSingleBytesWeak`

Provides straight-line byte-level witness extraction (`extractBytesSingleU` for generated keys and
`extractBytesSingleK` for fixed keys without fixed columns) and tight / 124.1-bit knowledge
soundness theorems for both the shipped compact single-proof verifier
(`Profile.verifyCompactSingleBytes`) and the weak compact single-proof verifier without the
quotient-domain bound (`Profile.verifyCompactSingleBytesWeak`), across all three EP1 presets
(`FriParams.compact400KBBalanced`, `FriParams.ultraCompact400KBZk`, `FriParams.compact400KBFast`).

Because the single-proof domain separation `DomainSep.v6Single` shares the Merkle leaf and node
compression domains of `DomainSep.v6Batch`, the Merkle entries of the byte-level log (`merkleLogOf`)
determine the same committed rows (`byteRowsU`) as the simulated ideal log. The out-of-domain point
`byteZetaSingleU` / `byteZetaSingleK` is read off the byte-level log via the log-strict challenger
`strictLog .v6Single l`, and `openSelect` selects a member of the shard ball with quotients opening
to the proof at that point.

## Main definitions

* `byteZetaSingleU`, `byteZetaSingleK`: out-of-domain points read from the byte-level log.
* `extractTupleSingleU`, `extractBytesSingleUOf`, `extractBytesSingleU`: straight-line extractor
  for generated keys.
* `extractTupleSingleK`, `extractBytesSingleKOf`, `extractBytesSingleK`: straight-line extractor
  for fixed keys without fixed traces.
* `ExtractedFieldPlainBaseValidSingleU`, `ExtractedPlainBaseValidSingleU`,
  `ExtractedFieldPlainBaseValidSingleK`, `ExtractedPlainBaseValidSingleK` (with `.holds` lemmas
  recovering `OneShardStatementHoldsFieldPlainBase` and `OneShardStatementHoldsPlainBase`).

## Main results

* `verifyCompactSingleBytes_knowledge_<preset>_{keyed_plain_field_base,keyed_plain_base_unique,noFixed_plain_field_base,noFixed_plain_base,checked_plain_field_base,noFixed_checked_plain_field_base}_{tight,bits_124_1}`
* `verifyCompactSingleBytesWeak_knowledge_<preset>_{keyed_plain_field_base,keyed_plain_base_unique,noFixed_plain_field_base,noFixed_plain_base,checked_plain_field_base,noFixed_checked_plain_field_base}_{tight,bits_124_1}`
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
  Cryptix.CertiFRI.Fri
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed ByteFaithful UnpinnedWalk UnpinnedWalkSingle
  VerifyBytesPinnedKeyed VerifyBytesUnpinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase IdealCoords
  TranscriptSim ExtractWords CommitOutputs ChainCoupling PinnedWalk PinnedWalkFamily
  VerifyBytesPinnedExtract VerifyBytesUnpinnedExtract VerifyBytesCompactSingle KeyChecked
  TightBound
open Polynomial

private theorem neZero_max32S (n : ℕ) : NeZero (max 32 n) := ⟨by omega⟩
attribute [local instance] neZero_max32S

/-! ## Merkle rows in the single-proof domain -/

section MerkleSingle

theorem merkleQ_v6Single_eq : merkleQ .v6Single = merkleQ .v6Batch := rfl

theorem spongeHashLookup_eq_merkleLogOf_single {fslots slots : ℕ} [NeZero fslots] [NeZero slots]
    {W : Digest ≃ (Fin 4 → UInt64)} {G : Grammar} {s₀ : Digest} {l : Log ByteAns}
    {st : St fslots slots} {l' : CLog fslots slots}
    {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    (hr : Reach W .v6Single G s₀ l st l') (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hkeys : ∀ x, L.dlookup x ≠ none → ∃ i, l'.dlookup ⟨x, i⟩ ≠ none) :
    spongeHashLookup L = spongeHashLookup (merkleLogOf (fslots := fslots) (slots := slots) l) := by
  have hfwd : ∀ q y, spongeHashLookup (merkleLogOf (fslots := fslots) (slots := slots) l) q =
      some y → spongeHashLookup L q = some y := by
    intro q y h
    obtain ⟨x, hx, hxy⟩ := (spongeHashLookup_merkleLogOf l q y).mp h
    have hx' : merkleQ .v6Single x = some q := by rw [merkleQ_v6Single_eq]; exact hx
    have h₁ := (Reach.merkle W .v6Single G s₀ hr).1 x q y hx' hxy
    obtain ⟨y', hy', hyd⟩ := hco (.other q) ⟨0, Nat.one_pos⟩ y h₁
    unfold spongeHashLookup
    rw [hy']
    exact congrArg some hyd
  funext q
  cases hm : spongeHashLookup (merkleLogOf (fslots := fslots) (slots := slots) l) q with
  | some y => exact hfwd q y hm
  | none =>
    cases hL : spongeHashLookup L q with
    | none => rfl
    | some y =>
      exfalso
      obtain ⟨i, hi⟩ := hkeys (.other q) fun h => by
        unfold spongeHashLookup at hL; rw [h] at hL; cases hL
      have hi0 : (⟨.other q, i⟩ : Σ x : IdealQ, Fin (idealN fslots slots x)) = otherQ q := by
        have : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst this
        rfl
      rw [hi0] at hi
      obtain ⟨x, hx, hxl⟩ := (Reach.merkle W .v6Single G s₀ hr).2 q hi
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp hxl
      have hx' : merkleQ .v6Batch x = some q := by rw [← merkleQ_v6Single_eq]; exact hx
      have := (spongeHashLookup_merkleLogOf (fslots := fslots) (slots := slots) l q y').mpr
        ⟨x, hx', hy'⟩
      rw [hm] at this
      cases this

theorem spongeCommittedRow_merkleLogOf_single {fslots slots : ℕ} [NeZero fslots] [NeZero slots]
    {W : Digest ≃ (Fin 4 → UInt64)} {G : Grammar} {s₀ : Digest} {l : Log ByteAns}
    {st : St fslots slots} {l' : CLog fslots slots}
    {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    (hr : Reach W .v6Single G s₀ l st l') (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hkeys : ∀ x, L.dlookup x ≠ none → ∃ i, l'.dlookup ⟨x, i⟩ ≠ none) :
    spongeCommittedRow L =
      spongeCommittedRow (merkleLogOf (fslots := fslots) (slots := slots) l) :=
  spongeCommittedRow_congr_lookup (spongeHashLookup_eq_merkleLogOf_single hr hco hkeys)

end MerkleSingle

/-! ## Commitments opened by accepting single-proof runs under `shapeOkWith qlog` -/

section CommitOutputsSingle

theorem commitOutputs_of_verifyTensorMultiArityWith {σ F EF D : Type}
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
    {qlog : Circuit F → ℕ} {H₁ : MerkleHasher F D} {H₂ : MerkleHasher EF D}
    {C : Challenger σ F EF D} {init : σ} {sys : System F D} {claims : Array (Array F)}
    {proof : Proof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hq : 0 < sys.fri.numQueries)
    (h : verifyTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂) C init sys claims proof =
      true) :
    IsHashOutput H₁ proof.stage1Commit ∧ IsHashOutput H₁ proof.stage2Commit ∧
      IsHashOutput H₁ proof.quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → IsHashOutput H₁ c := by
  simp only [verifyTensorMultiArityWith, checkAfterChallengesTensorMultiArity,
    Bool.and_eq_true] at h
  exact forall_commitment_openingClaims sys _ _ fun _ hi =>
    isHashOutput_of_verifyClaimsFromTensorMultiArity h.2.2.1.2 hq hi

end CommitOutputsSingle

/-! ## Shared out-of-domain point for single proofs under `shapeOkWith qlog` -/

section WalkZetaSingle

/-- Out-of-domain point of a single proof read off the byte-level log for a generated key. -/
noncomputable def byteZetaSingleU (k₀ : Key) (sys : System Goldilocks Digest) (l : Log ByteAns)
    (d : Digest) (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) : GoldilocksExt3 :=
  (mainChallenges (strictLog .v6Single l)
    (lcOfS (strictLog .v6Single l) (some (v6SingleInit (keyWith k₀ d)))
      (sys.withFixedCommit d) a.claims a.proof).2.2 a.proof).zeta

/-- Out-of-domain point of a single proof read off the byte-level log for a fixed key. -/
noncomputable def byteZetaSingleK (key : Key) (sys : System Goldilocks Digest) (l : Log ByteAns)
    (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) : GoldilocksExt3 :=
  (mainChallenges (strictLog .v6Single l)
    (lcOfS (strictLog .v6Single l) (some (v6SingleInit key)) sys a.claims a.proof).2.2
    a.proof).zeta

theorem single_walk_zetaWith {qlog : Circuit Goldilocks → ℕ} {P : Profile} {key : Key}
    {sys : System Goldilocks Digest}
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (s₀ : Digest) {l : Log ByteAns}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Single l (singleGrammar P key sys) s₀ f)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (claims : Array (Array Goldilocks))
    (proof : Proof Goldilocks GoldilocksExt3 Digest (prunedMmcs H₁).MultiProof
      (prunedMmcs H₂).MultiProof)
    (hcov : Admissible.preambleCoveredOk P.bounds
      ⟨#[⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩], #[]⟩ = true)
    (hstrict : verifyTensorMultiArityWith qlog (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Single l) (some (v6SingleInit key)) sys claims proof = true) :
    (mainChallenges (strictLog .v6Single l)
      (lcOfS (strictLog .v6Single l) (some (v6SingleInit key)) sys claims proof).2.2 proof).zeta =
      (mainChallenges (idealChal s₀ f)
        (lcOfS (idealChal s₀ f) UStateTensor.init sys claims proof).2.2 proof).zeta := by
  have hNA := noneAbsorbing_strictLog .v6Single l
  have hN := boundsLE_boundsMax sys P.bounds
  have hf0 : 0 < fslots := by omega
  obtain ⟨-, hhdrs, -, -⟩ := Admissible.preambleCoveredOk_spec hcov
  have hcl := hhdrs ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩
    (Array.mem_toList_iff.mp (List.mem_singleton.mpr rfl))
  set m0 : RawMsg := firstMessage sys proof claims
  rcases hlc : lookupChallenges (strictLog .v6Single l)
      ((strictLog .v6Single l).observeAll (some (v6SingleInit key)) m0) with ⟨β, γ, _ | sγ⟩
  · exfalso
    have hlc0 : lcOfS (strictLog .v6Single l) (some (v6SingleInit key)) sys claims proof =
        (β, γ, none) := hlc
    have := verifyTensorMultiArity_of_lookup_noneWith (qlog := qlog) hNA (prunedMmcs H₁)
      (prunedMmcs H₂) (some (v6SingleInit key)) sys claims proof (by rw [hlc0])
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  have hlc0 : lcOfS (strictLog .v6Single l) (some (v6SingleInit key)) sys claims proof =
      (β, γ, some sγ) := hlc
  have hs := hstrict
  rw [verifyTensorMultiArity_eqWith, hlc0] at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨hshape, -⟩, -, hchk⟩ := hs
  have hhdr : HeaderOk sys P.bounds.toBounds
      ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ :=
    headerOk_ofWith (qlog := qlog) hshape rfl rfl hcl.1 hcl.2
  have hinit := v6SingleInit_eq_absorbing key
  rw [hinit] at hlc
  cases hst : (mainChallenges (strictLog .v6Single l) (some sγ) proof).state with
  | none =>
    rw [hNA.checkAfterChallengesTensorMultiArity_of_none _ _ sys proof _ β γ _ hst] at hchk
    exact absurd hchk Bool.false_ne_true
  | some sζ =>
  set ζ := (mainChallenges (strictLog .v6Single l) (some sγ) proof).zeta
  set oclaims := openingClaims sys proof ζ
  have hshapeC : claimShape oclaims = starkShape sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) proof.active
      proof.logDegrees :=
    claimShape_openingClaimsWith (qlog := qlog) sys proof hshape ζ
  have hfne : proof.openingProof.finalPoly.size ≠ 0 :=
    finalPoly_ne_of_checkAfterChallengesTensorMultiArity hchk
  have hok := roundOKS_chain key hN hNp proof hhdr (β := β) (γ := γ) hshapeC
    (claimValues_openingClaims_ne_nil'With (qlog := qlog) sys proof hshape ζ) hfne
  have hsch := schedS_chain key hN hNp hhdr
    (ms := shardChainS m0 β γ proof oclaims sys.fri) rfl hshapeC
  obtain ⟨-, -, hA⟩ := prefixU_joint (G := singleGrammar P key sys)
    (ms := shardChainS m0 β γ proof oclaims sys.fri) s₀ f hc (by omega)
    (hok 0 (by omega)) (hok 1 (by omega)) (hsch 0) (hsch 1) hlc rfl
  obtain ⟨-, hζ', -⟩ := mainChallenges_joint s₀ f hc hf0 proof hA rfl rfl
    (hok 2 (by omega)) (hok 3 (by omega)) (hsch 2) (hsch 3) hst
  rw [hlc0]
  exact hζ'

theorem byteZetaSingleU_eq_zetaOfSingleTensorMultiWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots]
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (s₀ : Digest) {l st l' L} {a : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hr : Reach DigestWords.digestWords .v6Single (singleGrammarFam P k₀ sys) s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (singleGrammarFam P k₀ sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L)
    (hacc : FixedAcceptsSingleWith (qlog := qlog) P k₀ sys T l a)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) :
    byteZetaSingleU k₀ sys l a.1 a.2 =
      zetaOfSingleTensorMulti s₀ starkModel (sys.withFixedCommit a.1) f a.2 := by
  obtain ⟨-, hs⟩ := hacc
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  have hs' := hs (mergedOracle (sep := .v6Single) l f) (mergedOracle_agrees l f)
  rw [h₁, h₂, Bool.and_eq_true] at hs'
  obtain ⟨p₁, p₂, p₃⟩ := singleGrammarFam_props P k₀ sys
  have hc := SimCoupling.couplingFacts_of_reach .v6Single (singleGrammarFam P k₀ sys) s₀
    p₁ p₂ p₃ hr hco hb hb' hf
  have hc' := couplingFacts_of_agrees .v6Single l
    (singleGrammarFam_agrees (boundsLE_boundsMax sys P.bounds) hNp
      (congrArg ChallengerState.input (v6SingleInit_keyWith k₀ a.1)) a.1) hc
  unfold byteZetaSingleU
  rw [zetaOfSingleTensorMulti_eq_mainChallenges s₀ starkModel (sys.withFixedCommit a.1) f a.2]
  exact single_walk_zetaWith (qlog := qlog) (sys := sys.withFixedCommit a.1) hNp hfslots s₀ hc'
    _ _ a.2.claims a.2.proof (preambleCoveredOk_of_preambleChecks hs'.1) hs'.2

theorem byteZetaSingleK_eq_zetaOfSingleTensorMultiWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots]
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfslots : 32 ≤ fslots)
    (s₀ : Digest) {l st l' L} {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hr : Reach DigestWords.digestWords .v6Single (singleGrammar P key sys) s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (singleGrammar P key sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L)
    (hacc : StrictAcceptsSingleWith (qlog := qlog) P key sys l a)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) :
    byteZetaSingleK key sys l a = zetaOfSingleTensorMulti s₀ starkModel sys f a := by
  obtain ⟨p₁, p₂, p₃⟩ := singleGrammar_props P key sys
  have hc := SimCoupling.couplingFacts_of_reach .v6Single (singleGrammar P key sys) s₀
    p₁ p₂ p₃ hr hco hb hb' hf
  have hs := hacc (mergedOracle (sep := .v6Single) l f) (mergedOracle_agrees l f)
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [h₁, h₂, Bool.and_eq_true] at hs
  unfold byteZetaSingleK
  rw [zetaOfSingleTensorMulti_eq_mainChallenges s₀ starkModel sys f a]
  exact single_walk_zetaWith (qlog := qlog) hNp hfslots s₀ hc _ _ a.claims a.proof
    (preambleCoveredOk_of_preambleChecks hs.1) hs.2

end WalkZetaSingle

/-! ## Straight-line byte-level extractors and validity predicates -/

section ExtractorSingle

/-- Header of a single proof attempt. -/
def singleHeader (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    ShardHeader Goldilocks Digest :=
  ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩

/-- Selected tuple of a single proof for a generated key. -/
noncomputable def extractTupleSingleU (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    ShardTuple (sys.withFixedCommit d) a.proof.active (fun c => w12 c + qwOf starkModel c)
      Fp3Model :=
  openSelect starkModel (sys.withFixedCommit d) θ (byteRowsU sys l) (singleHeader a) a.proof
    (byteZetaSingleU k₀ sys l d a)

/-- Extracted witness family of a decoded single proof for a generated key. -/
noncomputable def extractBytesSingleUOf (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  oneShardTuple (sys.withFixedCommit d) (singleHeader a)
    (projShard12 starkModel (sys.withFixedCommit d) (extractTupleSingleU k₀ sys θ l d a))

/-- Straight-line byte-level extractor for `verifyCompactSingleBytes` /
`verifyCompactSingleBytesWeak` with a generated key. -/
noncomputable def extractBytesSingleU (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (claimsBytes compactBytes : ByteArray) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  extractBytesSingleUOf k₀ sys θ l d
    (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes)

/-- Selected tuple of a single proof for a fixed key without fixed traces. -/
noncomputable def extractTupleSingleK (key : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    ShardTuple sys a.proof.active (fun c => w12 c + qwOf starkModel c) Fp3Model :=
  openSelect starkModel sys θ (byteRowsU sys l) (singleHeader a) a.proof
    (byteZetaSingleK key sys l a)

/-- Extracted witness family of a decoded single proof for a fixed key without fixed traces. -/
noncomputable def extractBytesSingleKOf (key : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  oneShardTuple sys (singleHeader a)
    (projShard12 starkModel sys (extractTupleSingleK key sys θ l a))

/-- Straight-line byte-level extractor for `verifyCompactSingleBytes` /
`verifyCompactSingleBytesWeak` with a fixed key without fixed traces. -/
noncomputable def extractBytesSingleK (key : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (claimsBytes compactBytes : ByteArray) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Fp3Model[X] :=
  extractBytesSingleKOf key sys θ l (compactSingleOf key.compactShape claimsBytes compactBytes)

/-- Stage-1 uniqueness of the single-proof extraction for a generated key. -/
def ExtractedStageOneUniqueSingleU (k₀ : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (d : Digest) (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys l) a.proof.active
      a.proof.logDegrees a.proof.stage1Commit a.proof.stage2Commit a.proof.quotientCommit θ
      (fun c => w12 c + qwOf starkModel c) (extractTupleSingleU k₀ sys θ l d a) ∧
    OpensTo starkModel (sys.withFixedCommit d) a.proof.active a.proof.logDegrees a.proof
      (byteZetaSingleU k₀ sys l d a) (extractTupleSingleU k₀ sys θ l d a) ∧
    ∀ U : ShardTuple (sys.withFixedCommit d) a.proof.active w01 Fp3Model,
      InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys l) a.proof.active
        a.proof.logDegrees a.proof.stage1Commit default default θ w01 U →
      (∀ i j, (U i j).eval (starkModel.ext.toModel (byteZetaSingleU k₀ sys l d a)) =
        (projShard01 (sys.withFixedCommit d)
          (projShard12 starkModel (sys.withFixedCommit d) (extractTupleSingleU k₀ sys θ l d a))
          i j).eval (starkModel.ext.toModel (byteZetaSingleU k₀ sys l d a))) →
      U = projShard01 (sys.withFixedCommit d)
        (projShard12 starkModel (sys.withFixedCommit d) (extractTupleSingleU k₀ sys θ l d a))

/-- Extracted witness is a field witness with unique stage-1 projection (generated key). -/
def ExtractedFieldValidSingleU (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest)
    (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  FieldWitness starkModel sys T (oneShardBounds sys B) a.preamble
      (extractBytesSingleUOf k₀ sys θ l d a) ∧
    ExtractedStageOneUniqueSingleU k₀ sys θ l d a

/-- Extracted witness is a plain base-field witness with field balance and unique stage-1
projection (generated key). -/
def ExtractedFieldPlainBaseValidSingleU (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest)
    (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  (∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
    FieldWitnessPlain starkModel sys T (oneShardBounds sys B) a.preamble
        (fun h p => projTuple1 _ (extractBytesSingleUOf k₀ sys θ l d a h p)) ∧
      StageOneTables starkModel sys T Goldilocks.toZMod a.preamble
        (fun h p => projTuple1 _ (extractBytesSingleUOf k₀ sys θ l d a h p)) t) ∧
    ExtractedStageOneUniqueSingleU k₀ sys θ l d a

theorem ExtractedFieldPlainBaseValidSingleU.holds {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {θ : ℝ} {l : Log ByteAns} {d : Digest}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (h : ExtractedFieldPlainBaseValidSingleU k₀ sys T B θ l d a) :
    OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B a.preamble :=
  let ⟨⟨t, hpw, ht⟩, _⟩ := h
  ⟨_, t, hpw, ht⟩

/-- Extracted witness is a plain base-field witness with integer balance and unique stage-1
projection (generated key). -/
def ExtractedPlainBaseValidSingleU (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns) (d : Digest)
    (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  (∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
    PlainWitness starkModel sys T (oneShardBounds sys B) a.preamble
        (fun h p => projTuple1 _ (extractBytesSingleUOf k₀ sys θ l d a h p)) ∧
      StageOneTables starkModel sys T Goldilocks.toZMod a.preamble
        (fun h p => projTuple1 _ (extractBytesSingleUOf k₀ sys θ l d a h p)) t) ∧
    ExtractedStageOneUniqueSingleU k₀ sys θ l d a

theorem ExtractedPlainBaseValidSingleU.holds {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {θ : ℝ} {l : Log ByteAns} {d : Digest}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (h : ExtractedPlainBaseValidSingleU k₀ sys T B θ l d a) :
    OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod B a.preamble :=
  let ⟨⟨t, hpw, ht⟩, _⟩ := h
  ⟨_, t, hpw, ht⟩

/-- Stage-1 uniqueness of the single-proof extraction for a fixed key. -/
def ExtractedStageOneUniqueSingleK (key : Key) (sys : System Goldilocks Digest) (θ : ℝ)
    (l : Log ByteAns) (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  InShardBall starkModel sys (byteRowsU sys l) a.proof.active a.proof.logDegrees
      a.proof.stage1Commit a.proof.stage2Commit a.proof.quotientCommit θ
      (fun c => w12 c + qwOf starkModel c) (extractTupleSingleK key sys θ l a) ∧
    OpensTo starkModel sys a.proof.active a.proof.logDegrees a.proof
      (byteZetaSingleK key sys l a) (extractTupleSingleK key sys θ l a) ∧
    ∀ U : ShardTuple sys a.proof.active w01 Fp3Model,
      InShardBall starkModel sys (byteRowsU sys l) a.proof.active a.proof.logDegrees
        a.proof.stage1Commit default default θ w01 U →
      (∀ i j, (U i j).eval (starkModel.ext.toModel (byteZetaSingleK key sys l a)) =
        (projShard01 sys (projShard12 starkModel sys (extractTupleSingleK key sys θ l a))
          i j).eval (starkModel.ext.toModel (byteZetaSingleK key sys l a))) →
      U = projShard01 sys (projShard12 starkModel sys (extractTupleSingleK key sys θ l a))

/-- Extracted witness is a field witness with unique stage-1 projection (fixed key). -/
def ExtractedFieldValidSingleK (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns)
    (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  FieldWitness starkModel sys T (oneShardBounds sys B) a.preamble
      (extractBytesSingleKOf key sys θ l a) ∧
    ExtractedStageOneUniqueSingleK key sys θ l a

/-- Extracted witness is a plain base-field witness with field balance and unique stage-1
projection (fixed key). -/
def ExtractedFieldPlainBaseValidSingleK (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns)
    (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  (∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
    FieldWitnessPlain starkModel sys T (oneShardBounds sys B) a.preamble
        (fun h p => projTuple1 _ (extractBytesSingleKOf key sys θ l a h p)) ∧
      StageOneTables starkModel sys T Goldilocks.toZMod a.preamble
        (fun h p => projTuple1 _ (extractBytesSingleKOf key sys θ l a h p)) t) ∧
    ExtractedStageOneUniqueSingleK key sys θ l a

theorem ExtractedFieldPlainBaseValidSingleK.holds {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {θ : ℝ} {l : Log ByteAns}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (h : ExtractedFieldPlainBaseValidSingleK key sys T B θ l a) :
    OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B a.preamble :=
  let ⟨⟨t, hpw, ht⟩, _⟩ := h
  ⟨_, t, hpw, ht⟩

/-- Extracted witness is a plain base-field witness with integer balance and unique stage-1
projection (fixed key). -/
def ExtractedPlainBaseValidSingleK (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (B : BatchBounds) (θ : ℝ) (l : Log ByteAns)
    (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  (∃ t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks,
    PlainWitness starkModel sys T (oneShardBounds sys B) a.preamble
        (fun h p => projTuple1 _ (extractBytesSingleKOf key sys θ l a h p)) ∧
      StageOneTables starkModel sys T Goldilocks.toZMod a.preamble
        (fun h p => projTuple1 _ (extractBytesSingleKOf key sys θ l a h p)) t) ∧
    ExtractedStageOneUniqueSingleK key sys θ l a

theorem ExtractedPlainBaseValidSingleK.holds {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {B : BatchBounds} {θ : ℝ} {l : Log ByteAns}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (h : ExtractedPlainBaseValidSingleK key sys T B θ l a) :
    OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod B a.preamble :=
  let ⟨⟨t, hpw, ht⟩, _⟩ := h
  ⟨_, t, hpw, ht⟩

end ExtractorSingle

/-! ## Deterministic core: acceptance, base-field tables, and good-log bridge -/

section CoreSingle

private theorem logMaxHeight_le_of_singleCheckOfWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hma : P.multiArity = true)
    (hchk : P.singleCheckOfWith (qlog := qlog) G key sys a.claims a.proof = true) :
    logMaxHeight sys.fri.logBlowup
        (starkShape sys starkModel.extData.d a.proof.active a.proof.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks) := by
  simp only [Profile.singleCheckOfWith, Profile.verifySingleOfWith, hma, ↓reduceIte,
    Bool.and_eq_true, verifyTensorMultiArityWith, checkAfterChallengesTensorMultiArity] at hchk
  have hshape := hchk.2.1.1
  have hver := hchk.2.2.2.1.2
  simp only [verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule, Bool.and_eq_true] at hver
  have htwo := logMaxHeight_le_of_shapeOkMultiArity' hver.2.1
  rwa [claimShape_openingClaimsWith (qlog := qlog) sys _ hshape] at htwo

private theorem heights_of_singleCheckOfWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hma : P.multiArity = true)
    (hchk : P.singleCheckOfWith (qlog := qlog) G key sys a.claims a.proof = true) :
    ∀ q ∈ shardPairs a.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  intro q hq
  obtain ⟨hmem, hp⟩ := mem_shardPairs_iff.mp hq
  have hq0 : q.1 = 0 ∧ q.2.1 = singleHeader a := by
    rcases q with ⟨i, hdr, ci, pos⟩
    dsimp only at hmem ⊢
    cases i with
    | zero =>
      simp [SAttemptPruned.preamble] at hmem
      exact ⟨rfl, hmem.symm⟩
    | succ i =>
      simp [SAttemptPruned.preamble] at hmem
  rw [hq0.2] at hp ⊢
  simp only [Profile.singleCheckOfWith, Profile.verifySingleOfWith, hma, ↓reduceIte,
    Bool.and_eq_true, verifyTensorMultiArityWith] at hchk
  exact heights_of_shapeOkWith (qlog := qlog) hchk.2.1.1 rfl rfl _ hp

private theorem preOk_of_singleCheckOfWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hma : P.multiArity = true)
    (hchk : P.singleCheckOfWith (qlog := qlog) G key sys a.claims a.proof = true) :
    PreOk sys P.bounds.toBounds a.preamble := by
  simp only [Profile.singleCheckOfWith, Profile.verifySingleOfWith, hma, ↓reduceIte,
    Bool.and_eq_true, verifyTensorMultiArityWith] at hchk
  obtain ⟨hsh, hhdrs, hmsgs, hmlen⟩ :=
    Admissible.preambleCoveredOk_spec (preambleCoveredOk_of_preambleChecks hchk.1)
  refine ⟨hsh, fun h hm => ?_, hmsgs, hmlen⟩
  have heq : h = singleHeader a := by
    have := Array.mem_toList_iff.mpr hm
    simpa [SAttemptPruned.preamble, singleHeader] using this
  subst heq
  exact headerOk_ofWith (qlog := qlog) hchk.2.1.1 rfl rfl (hhdrs _ hm).1 (hhdrs _ hm).2

private theorem oneShard_of_verifyCompactSingleBytesOfWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {claimsBytes compactBytes : ByteArray}
    (hdec : decodeKey (encodeKey key) = some key) (hks : key.toSystem = some sys)
    (hma : P.multiArity = true)
    (hacc : P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey key) claimsBytes
      compactBytes = true) :
    let a := compactSingleOf key.compactShape claimsBytes compactBytes
    sys.fri = P.fri ∧
      logMaxHeight sys.fri.logBlowup
          (starkShape sys starkModel.extData.d a.proof.active a.proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := Goldilocks) ∧
      (∀ q ∈ shardPairs a.preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight) := by
  obtain ⟨hf, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheckWith (qlog := qlog) hdec hks hacc
  exact ⟨hf, logMaxHeight_le_of_singleCheckOfWith hma hchk, heights_of_singleCheckOfWith hma hchk⟩

private theorem tuplesBase_extractBytesSingleUOf {k₀ : Key} {sys : System Goldilocks Digest}
    {θ : ℝ} {l : Log ByteAns} {d : Digest}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hball : InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys l) a.proof.active
      a.proof.logDegrees a.proof.stage1Commit a.proof.stage2Commit a.proof.quotientCommit θ
      (fun c => w12 c + qwOf starkModel c) (extractTupleSingleU k₀ sys θ l d a))
    (htwo : logMaxHeight (sys.withFixedCommit d).fri.logBlowup
      (starkShape (sys.withFixedCommit d) starkModel.extData.d a.proof.active a.proof.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup) :
    TuplesBase starkModel a.preamble (extractBytesSingleUOf k₀ sys θ l d a) :=
  tuplesBase_oneShardTuple (M := starkModel) (sys := sys.withFixedCommit d) (pre := a.preamble)
    (hdr := singleHeader a) rfl hball htwo hθ

private theorem tuplesBase_extractBytesSingleKOf {key : Key} {sys : System Goldilocks Digest}
    {θ : ℝ} {l : Log ByteAns} {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hball : InShardBall starkModel sys (byteRowsU sys l) a.proof.active a.proof.logDegrees
      a.proof.stage1Commit a.proof.stage2Commit a.proof.quotientCommit θ
      (fun c => w12 c + qwOf starkModel c) (extractTupleSingleK key sys θ l a))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys starkModel.extData.d a.proof.active a.proof.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup) :
    TuplesBase starkModel a.preamble (extractBytesSingleKOf key sys θ l a) :=
  tuplesBase_oneShardTuple (M := starkModel) (sys := sys) (pre := a.preamble)
    (hdr := singleHeader a) rfl hball htwo hθ

private theorem extractedFieldPlainBaseValidSingleU_of_fieldWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ} {l : Log ByteAns} {d : Digest} {G : DomainSep.KeyedInput → Digest}
    {claimsBytes compactBytes : ByteArray}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hma : P.multiArity = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hacc : P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ d))
      claimsBytes compactBytes = true)
    (hv : ExtractedFieldValidSingleU k₀ sys T P.bounds θ l d
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes)) :
    ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds θ l d
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes) := by
  obtain ⟨hf, htwo, hheights⟩ :=
    oneShard_of_verifyCompactSingleBytesOfWith (hdec d) (hsys d) hma hacc
  rw [compactShape_keyWith] at htwo hheights
  have hf' : sys.fri = P.fri := hf
  have hθ' : 1 < θ * 2 ^ sys.fri.logBlowup := by rw [hf']; exact hθ
  have hbase := tuplesBase_extractBytesSingleUOf hv.2.1 htwo hθ'
  have hpw := hv.1.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hpw.2.1 hpw.2.2.1
    (twoAdic_pairs_of_logMaxHeight (hdr := singleHeader _) rfl htwo)
  exact ⟨⟨t, hpw, ht⟩, hv.2⟩

private theorem extractedPlainBaseValidSingleU_of_fieldWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ} {l : Log ByteAns} {d : Digest} {G : DomainSep.KeyedInput → Digest}
    {claimsBytes compactBytes : ByteArray}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toSystem = some (sys.withFixedCommit d))
    (hma : P.multiArity = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hacc : P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ d))
      claimsBytes compactBytes = true)
    (hv : ExtractedFieldValidSingleU k₀ sys T P.bounds θ l d
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes)) :
    ExtractedPlainBaseValidSingleU k₀ sys T P.bounds θ l d
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes) := by
  obtain ⟨hf, hchk, hadmit⟩ :=
    verifyCompactSingleBytesOf_singleCheckWith (qlog := qlog) (hdec d) (hsys d) hacc
  rw [compactShape_keyWith] at hchk hadmit
  have htwo := logMaxHeight_le_of_singleCheckOfWith hma hchk
  have hheights := heights_of_singleCheckOfWith hma hchk
  have hf' : sys.fri = P.fri := hf
  have hθ' : 1 < θ * 2 ^ sys.fri.logBlowup := by rw [hf']; exact hθ
  have hbase := tuplesBase_extractBytesSingleUOf hv.2.1 htwo hθ'
  have hpre' := preOk_of_singleCheckOfWith hma hchk
  have hpre : PreOk sys P.bounds.toBounds
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble :=
    ⟨hpre'.shards, fun h hm => ⟨(hpre'.header h hm).active, (hpre'.header h hm).logDegrees,
      (hpre'.header h hm).logDegree_le, (hpre'.header h hm).claims,
      (hpre'.header h hm).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  have hst : Model.statementOk sys
      (Model.preambleClaims
        (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble)
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble.messages =
      true := by
    have h := Profile.statementAdmitted_spec hadmit hstmt
    rw [statementOk_withFixedCommit] at h
    simpa [Model.preambleClaims, SAttemptPruned.preamble] using h
  obtain ⟨hdeg, hfix, hcons, -, hbal⟩ := hv.1
  have := fp3Model_charP
  have hint : IntWitness starkModel sys T (oneShardBounds sys P.bounds)
      (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes).preamble
      (extractBytesSingleUOf k₀ sys θ l d
        (compactSingleOf (keyWith k₀ default).compactShape claimsBytes compactBytes)) :=
    statementWitness_of_fieldWitness hpre (hdr := singleHeader _) rfl
      ⟨hdeg, hfix, hcons, hbal⟩ hkey hst
  have hpw := hint.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hpw.2.1 hpw.2.2.1
    (twoAdic_pairs_of_logMaxHeight (hdr := singleHeader _) rfl htwo)
  exact ⟨⟨t, hpw, ht⟩, hv.2⟩

private theorem extractedFieldPlainBaseValidSingleK_of_fieldWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ} {l : Log ByteAns} {G : DomainSep.KeyedInput → Digest}
    {claimsBytes compactBytes : ByteArray}
    (hdec : decodeKey (encodeKey key) = some key) (hks : key.toSystem = some sys)
    (hma : P.multiArity = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hacc : P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey key) claimsBytes
      compactBytes = true)
    (hv : ExtractedFieldValidSingleK key sys T P.bounds θ l
      (compactSingleOf key.compactShape claimsBytes compactBytes)) :
    ExtractedFieldPlainBaseValidSingleK key sys T P.bounds θ l
      (compactSingleOf key.compactShape claimsBytes compactBytes) := by
  obtain ⟨hf, htwo, hheights⟩ :=
    oneShard_of_verifyCompactSingleBytesOfWith hdec hks hma hacc
  have hθ' : 1 < θ * 2 ^ sys.fri.logBlowup := by rw [hf]; exact hθ
  have hbase := tuplesBase_extractBytesSingleKOf hv.2.1 htwo hθ'
  have hpw := hv.1.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hpw.2.1 hpw.2.2.1
    (twoAdic_pairs_of_logMaxHeight (hdr := singleHeader _) rfl htwo)
  exact ⟨⟨t, hpw, ht⟩, hv.2⟩

private theorem extractedPlainBaseValidSingleK_of_fieldWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ} {l : Log ByteAns} {G : DomainSep.KeyedInput → Digest}
    {claimsBytes compactBytes : ByteArray}
    (hdec : decodeKey (encodeKey key) = some key) (hks : key.toSystem = some sys)
    (hma : P.multiArity = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hacc : P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey key) claimsBytes
      compactBytes = true)
    (hv : ExtractedFieldValidSingleK key sys T P.bounds θ l
      (compactSingleOf key.compactShape claimsBytes compactBytes)) :
    ExtractedPlainBaseValidSingleK key sys T P.bounds θ l
      (compactSingleOf key.compactShape claimsBytes compactBytes) := by
  obtain ⟨hf, hchk, hadmit⟩ :=
    verifyCompactSingleBytesOf_singleCheckWith (qlog := qlog) hdec hks hacc
  have htwo := logMaxHeight_le_of_singleCheckOfWith hma hchk
  have hheights := heights_of_singleCheckOfWith hma hchk
  have hθ' : 1 < θ * 2 ^ sys.fri.logBlowup := by rw [hf]; exact hθ
  have hbase := tuplesBase_extractBytesSingleKOf hv.2.1 htwo hθ'
  have hpre := preOk_of_singleCheckOfWith hma hchk
  have hst : Model.statementOk sys
      (Model.preambleClaims (compactSingleOf key.compactShape claimsBytes compactBytes).preamble)
      (compactSingleOf key.compactShape claimsBytes compactBytes).preamble.messages = true := by
    have h := Profile.statementAdmitted_spec hadmit hstmt
    simpa [Model.preambleClaims, SAttemptPruned.preamble] using h
  obtain ⟨hdeg, hfix, hcons, -, hbal⟩ := hv.1
  have := fp3Model_charP
  have hint : IntWitness starkModel sys T (oneShardBounds sys P.bounds)
      (compactSingleOf key.compactShape claimsBytes compactBytes).preamble
      (extractBytesSingleKOf key sys θ l
        (compactSingleOf key.compactShape claimsBytes compactBytes)) :=
    statementWitness_of_fieldWitness hpre (hdr := singleHeader _) rfl
      ⟨hdeg, hfix, hcons, hbal⟩ hkey hst
  have hpw := hint.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) (ι := Goldilocks.toZMod)
    Fp3Model.embedHom_injective (fun _ => rfl) hbase.proj hpw.2.1 hpw.2.2.1
    (twoAdic_pairs_of_logMaxHeight (hdr := singleHeader _) rfl htwo)
  exact ⟨⟨t, hpw, ht⟩, hv.2⟩

private theorem exists_ne_digestS (r : Digest) : ∃ v : Digest, v ≠ r := by
  have : Nontrivial Digest :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_digest]; norm_num)
  exact exists_ne r

private noncomputable def avoidS (l : Log ByteAns) (v : Digest) :
    DomainSep.KeyedInput → Digest :=
  fun x => (l.dlookup x).getD v

private theorem avoidS_agrees (l : Log ByteAns) (v : Digest) :
    ∀ x y, l.dlookup x = some y → avoidS l v x = y :=
  fun x y h => by simp [avoidS, h]

private theorem answer_of_isHashOutputS {l : Log ByteAns} {r v : Digest} (hv : v ≠ r)
    (h : IsHashOutput (baseHasherOf .v6Single (avoidS l v)) r) :
    ∃ x, l.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q := by
  have h' : IsHashOutput (baseHasherOf .v6Batch (avoidS l v)) r := h
  obtain ⟨x, hx, q, hq⟩ := exists_merkleQ_of_isHashOutput h'
  refine ⟨x, ?_, q, hq⟩
  cases hlx : l.dlookup x with
  | none =>
    simp only [avoidS, hlx, Option.getD_none] at hx
    exact absurd hx hv
  | some y =>
    simp only [avoidS, hlx, Option.getD_some] at hx
    rw [hx]

private theorem extractedFieldValidSingleU_of_goodValidWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ} {s₀ : Digest} {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {d : Digest} {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest} {ζ : GoldilocksExt3}
    (hr : Reach DigestWords.digestWords .v6Single (singleGrammarFam P k₀ sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hacc : FixedAcceptsSingleWith (qlog := qlog) P k₀ sys T lb (d, a))
    (hnoHit : ¬ HasBad (JointHit s₀ (spongeStepDigests (F := Goldilocks) (EF := GoldilocksExt3))
      (starkSpongeMaxSteps P.bounds.toBounds 32)) L'')
    (hpre : L <+: L'') (hq : 0 < sys.fri.numQueries)
    (hpreOk : PreOk (sys.withFixedCommit d) P.bounds.toBounds a.preamble)
    (hζ : byteZetaSingleU k₀ sys lb d a = ζ)
    (hex : ∃ W : ShardTuple (sys.withFixedCommit d) a.proof.active
        (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel (sys.withFixedCommit d) (starkModel.baseRows (spongeCommittedRow L''))
        a.proof.active a.proof.logDegrees a.proof.stage1Commit a.proof.stage2Commit
        a.proof.quotientCommit θ (fun c => w12 c + qwOf starkModel c) W ∧
      OpensTo starkModel (sys.withFixedCommit d) a.proof.active a.proof.logDegrees a.proof ζ W)
    (hW : ∀ W : ShardTuple (sys.withFixedCommit d) a.proof.active
        (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel (sys.withFixedCommit d) (starkModel.baseRows (spongeCommittedRow L''))
        a.proof.active a.proof.logDegrees a.proof.stage1Commit a.proof.stage2Commit
        a.proof.quotientCommit θ (fun c => w12 c + qwOf starkModel c) W →
      OpensTo starkModel (sys.withFixedCommit d) a.proof.active a.proof.logDegrees a.proof ζ W →
      OneShardFieldWitness starkModel sys T a.preamble
          (oneShardTuple (sys.withFixedCommit d) (singleHeader a)
            (projShard12 starkModel (sys.withFixedCommit d) W)) ∧
        ∀ U : ShardTuple (sys.withFixedCommit d) a.proof.active w01 Fp3Model,
          InShardBall starkModel (sys.withFixedCommit d)
            (starkModel.baseRows (spongeCommittedRow L'')) a.proof.active a.proof.logDegrees
            a.proof.stage1Commit default default θ w01 U →
          (∀ i j, (U i j).eval (starkModel.ext.toModel ζ) =
            (projShard01 (sys.withFixedCommit d)
              (projShard12 starkModel (sys.withFixedCommit d) W) i j).eval
              (starkModel.ext.toModel ζ)) →
          U = projShard01 (sys.withFixedCommit d)
            (projShard12 starkModel (sys.withFixedCommit d) W)) :
    ExtractedFieldValidSingleU k₀ sys T P.bounds θ lb d a := by
  have hlookL := spongeHashLookup_eq_merkleLogOf_single hr hco hkeys
  have hrowsL := spongeCommittedRow_merkleLogOf_single hr hco hkeys
  have hrows : ∀ r, (∃ x, lb.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q) →
      spongeCommittedRow L'' r =
        spongeCommittedRow (merkleLogOf (fslots := max 32 (fslotsBound sys 3))
          (slots := sys.fri.numQueries + 1) lb) r := by
    rintro r ⟨x, hx, q, hq'⟩
    have h1 := (spongeHashLookup_merkleLogOf (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) lb q r).mpr ⟨x, hq', hx⟩
    have h2 : spongeHashLookup L q = some r := by rw [hlookL]; exact h1
    obtain ⟨t, rfl⟩ := hpre
    rw [spongeCommittedRow_append_of_present (present_of_dlookup_other h2) hnoHit, hrowsL]
  have hout : ∀ v,
      IsHashOutput (baseHasherOf .v6Single (avoidS lb v)) a.proof.stage1Commit ∧
        IsHashOutput (baseHasherOf .v6Single (avoidS lb v)) a.proof.stage2Commit ∧
        IsHashOutput (baseHasherOf .v6Single (avoidS lb v)) a.proof.quotientCommit := by
    intro v
    have hs := hacc.2 (avoidS lb v) (avoidS_agrees lb v)
    obtain ⟨h₁, h₂, h₃, -⟩ := commitOutputs_of_verifyTensorMultiArityWith (qlog := qlog)
      (H₁ := baseHasherOf .v6Single (avoidS lb v)) (H₂ := ext3HasherOf .v6Single (avoidS lb v))
      (sys := sys.withFixedCommit d) hq (Bool.and_eq_true _ _ |>.mp hs).2
    exact ⟨h₁, h₂, h₃⟩
  have hc1 : ∃ x, lb.dlookup x = some a.proof.stage1Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestS a.proof.stage1Commit
    exact answer_of_isHashOutputS hv (hout v).1
  have hc2 : ∃ x, lb.dlookup x = some a.proof.stage2Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestS a.proof.stage2Commit
    exact answer_of_isHashOutputS hv (hout v).2.1
  have hc3 : ∃ x, lb.dlookup x = some a.proof.quotientCommit ∧
      ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestS a.proof.quotientCommit
    exact answer_of_isHashOutputS hv (hout v).2.2
  have hkeyD : ∃ x, lb.dlookup x = some d ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestS d
    have h : Cryptix.CertiFRI.Merkle.root (baseHasherOf .v6Batch (avoidS lb v))
        (fixedMatsF starkModel sys T) = d := hacc.1 (avoidS lb v) (avoidS_agrees lb v)
    refine answer_of_isHashOutputS hv ?_
    rw [← h]; exact isHashOutput_root _ _
  have h3 : ∀ root, (sys.withFixedCommit d).preprocessedCommit = some root →
      byteRowsU sys lb root = starkModel.baseRows (spongeCommittedRow L'') root := by
    intro root hroot; cases hroot; exact baseRows_congr _ (hrows d hkeyD).symm
  have hs1 : byteRowsU sys lb a.proof.stage1Commit =
      starkModel.baseRows (spongeCommittedRow L'') a.proof.stage1Commit :=
    baseRows_congr _ (hrows _ hc1).symm
  have hs2 : byteRowsU sys lb a.proof.stage2Commit =
      starkModel.baseRows (spongeCommittedRow L'') a.proof.stage2Commit :=
    baseRows_congr _ (hrows _ hc2).symm
  have hs3 : byteRowsU sys lb a.proof.quotientCommit =
      starkModel.baseRows (spongeCommittedRow L'') a.proof.quotientCommit :=
    baseRows_congr _ (hrows _ hc3).symm
  have hball : ∀ W : ShardTuple (sys.withFixedCommit d) a.proof.active
      (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys lb) a.proof.active
          a.proof.logDegrees a.proof.stage1Commit a.proof.stage2Commit a.proof.quotientCommit θ
          (fun c => w12 c + qwOf starkModel c) W ↔
        InShardBall starkModel (sys.withFixedCommit d)
          (starkModel.baseRows (spongeCommittedRow L'')) a.proof.active a.proof.logDegrees
          a.proof.stage1Commit a.proof.stage2Commit a.proof.quotientCommit θ
          (fun c => w12 c + qwOf starkModel c) W :=
    fun W => inShardBall_congr hs1 hs2 hs3 h3
  have hexB : ∃ W, InShardBall starkModel (sys.withFixedCommit d) (byteRowsU sys lb)
      a.proof.active a.proof.logDegrees a.proof.stage1Commit a.proof.stage2Commit
      a.proof.quotientCommit θ (fun c => w12 c + qwOf starkModel c) W ∧
      OpensTo starkModel (sys.withFixedCommit d) a.proof.active a.proof.logDegrees a.proof
        (byteZetaSingleU k₀ sys lb d a) W := by
    obtain ⟨W, hWb, hWo⟩ := hex
    exact ⟨W, (hball W).mpr hWb, hζ.symm ▸ hWo⟩
  obtain ⟨hWb, hWo⟩ := openSelect_spec (hdr := singleHeader a) hexB
  obtain ⟨hfw, huniq⟩ := hW _ ((hball _).mp hWb) (hζ ▸ hWo)
  have hpreS : PreOk sys P.bounds.toBounds a.preamble :=
    ⟨hpreOk.shards, fun h hm => ⟨(hpreOk.header h hm).active, (hpreOk.header h hm).logDegrees,
      (hpreOk.header h hm).logDegree_le, (hpreOk.header h hm).claims,
      (hpreOk.header h hm).claim_len⟩, hpreOk.messages, hpreOk.message_len⟩
  refine ⟨Cryptix.CertiFRI.Exec.Stark.fieldWitness_of_oneShardFieldWitness hpreS (hdr := singleHeader a)
    rfl hfw, hWb, hWo, fun U hUb hev => ?_⟩
  exact huniq U ((inShardBall01_congr hs1 h3).mp hUb) (fun i j => hζ ▸ hev i j)

private theorem extractedFieldValidSingleK_of_goodValidWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ} {s₀ : Digest} {lb : Log ByteAns}
    {st : St (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {l2 : CLog (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest} {ζ : GoldilocksExt3}
    (hr : Reach DigestWords.digestWords .v6Single (singleGrammar P key sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2)
    (hkeys : KeysIn L l2)
    (hacc : StrictAcceptsSingleWith (qlog := qlog) P key sys lb a)
    (hnoHit : ¬ HasBad (JointHit s₀ (spongeStepDigests (F := Goldilocks) (EF := GoldilocksExt3))
      (starkSpongeMaxSteps P.bounds.toBounds 32)) L'')
    (hpre : L <+: L'') (hq : 0 < sys.fri.numQueries)
    (hpreOk : PreOk sys P.bounds.toBounds a.preamble)
    (hζ : byteZetaSingleK key sys lb a = ζ)
    (hex : ∃ W : ShardTuple sys a.proof.active (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L''))
        a.proof.active a.proof.logDegrees a.proof.stage1Commit a.proof.stage2Commit
        a.proof.quotientCommit θ (fun c => w12 c + qwOf starkModel c) W ∧
      OpensTo starkModel sys a.proof.active a.proof.logDegrees a.proof ζ W)
    (hW : ∀ W : ShardTuple sys a.proof.active (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L''))
        a.proof.active a.proof.logDegrees a.proof.stage1Commit a.proof.stage2Commit
        a.proof.quotientCommit θ (fun c => w12 c + qwOf starkModel c) W →
      OpensTo starkModel sys a.proof.active a.proof.logDegrees a.proof ζ W →
      OneShardFieldWitness starkModel sys T a.preamble
          (oneShardTuple sys (singleHeader a) (projShard12 starkModel sys W)) ∧
        ∀ U : ShardTuple sys a.proof.active w01 Fp3Model,
          InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L''))
            a.proof.active a.proof.logDegrees a.proof.stage1Commit default default θ w01 U →
          (∀ i j, (U i j).eval (starkModel.ext.toModel ζ) =
            (projShard01 sys (projShard12 starkModel sys W) i j).eval
              (starkModel.ext.toModel ζ)) →
          U = projShard01 sys (projShard12 starkModel sys W)) :
    ExtractedFieldValidSingleK key sys T P.bounds θ lb a := by
  have hlookL := spongeHashLookup_eq_merkleLogOf_single hr hco hkeys
  have hrowsL := spongeCommittedRow_merkleLogOf_single hr hco hkeys
  have hrows : ∀ r, (∃ x, lb.dlookup x = some r ∧ ∃ q, merkleQ .v6Batch x = some q) →
      spongeCommittedRow L'' r =
        spongeCommittedRow (merkleLogOf (fslots := max 32 (fslotsBound sys 3))
          (slots := sys.fri.numQueries + 1) lb) r := by
    rintro r ⟨x, hx, q, hq'⟩
    have h1 := (spongeHashLookup_merkleLogOf (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) lb q r).mpr ⟨x, hq', hx⟩
    have h2 : spongeHashLookup L q = some r := by rw [hlookL]; exact h1
    obtain ⟨t, rfl⟩ := hpre
    rw [spongeCommittedRow_append_of_present (present_of_dlookup_other h2) hnoHit, hrowsL]
  have hout : ∀ v,
      IsHashOutput (baseHasherOf .v6Single (avoidS lb v)) a.proof.stage1Commit ∧
        IsHashOutput (baseHasherOf .v6Single (avoidS lb v)) a.proof.stage2Commit ∧
        IsHashOutput (baseHasherOf .v6Single (avoidS lb v)) a.proof.quotientCommit ∧
        ∀ c, sys.preprocessedCommit = some c →
          IsHashOutput (baseHasherOf .v6Single (avoidS lb v)) c := by
    intro v
    have hs := hacc (avoidS lb v) (avoidS_agrees lb v)
    exact commitOutputs_of_verifyTensorMultiArityWith (qlog := qlog)
      (H₁ := baseHasherOf .v6Single (avoidS lb v)) (H₂ := ext3HasherOf .v6Single (avoidS lb v))
      (sys := sys) hq (Bool.and_eq_true _ _ |>.mp hs).2
  have hc1 : ∃ x, lb.dlookup x = some a.proof.stage1Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestS a.proof.stage1Commit
    exact answer_of_isHashOutputS hv (hout v).1
  have hc2 : ∃ x, lb.dlookup x = some a.proof.stage2Commit ∧ ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestS a.proof.stage2Commit
    exact answer_of_isHashOutputS hv (hout v).2.1
  have hc3 : ∃ x, lb.dlookup x = some a.proof.quotientCommit ∧
      ∃ q, merkleQ .v6Batch x = some q := by
    obtain ⟨v, hv⟩ := exists_ne_digestS a.proof.quotientCommit
    exact answer_of_isHashOutputS hv (hout v).2.2.1
  have h3 : ∀ root, sys.preprocessedCommit = some root →
      byteRowsU sys lb root = starkModel.baseRows (spongeCommittedRow L'') root := by
    intro root hroot
    have hc4 : ∃ x, lb.dlookup x = some root ∧ ∃ q, merkleQ .v6Batch x = some q := by
      obtain ⟨v, hv⟩ := exists_ne_digestS root
      exact answer_of_isHashOutputS hv ((hout v).2.2.2 root hroot)
    exact baseRows_congr _ (hrows root hc4).symm
  have hs1 : byteRowsU sys lb a.proof.stage1Commit =
      starkModel.baseRows (spongeCommittedRow L'') a.proof.stage1Commit :=
    baseRows_congr _ (hrows _ hc1).symm
  have hs2 : byteRowsU sys lb a.proof.stage2Commit =
      starkModel.baseRows (spongeCommittedRow L'') a.proof.stage2Commit :=
    baseRows_congr _ (hrows _ hc2).symm
  have hs3 : byteRowsU sys lb a.proof.quotientCommit =
      starkModel.baseRows (spongeCommittedRow L'') a.proof.quotientCommit :=
    baseRows_congr _ (hrows _ hc3).symm
  have hball : ∀ W : ShardTuple sys a.proof.active (fun c => w12 c + qwOf starkModel c) Fp3Model,
      InShardBall starkModel sys (byteRowsU sys lb) a.proof.active a.proof.logDegrees
          a.proof.stage1Commit a.proof.stage2Commit a.proof.quotientCommit θ
          (fun c => w12 c + qwOf starkModel c) W ↔
        InShardBall starkModel sys (starkModel.baseRows (spongeCommittedRow L''))
          a.proof.active a.proof.logDegrees a.proof.stage1Commit a.proof.stage2Commit
          a.proof.quotientCommit θ (fun c => w12 c + qwOf starkModel c) W :=
    fun W => inShardBall_congr hs1 hs2 hs3 h3
  have hexB : ∃ W, InShardBall starkModel sys (byteRowsU sys lb) a.proof.active
      a.proof.logDegrees a.proof.stage1Commit a.proof.stage2Commit a.proof.quotientCommit θ
      (fun c => w12 c + qwOf starkModel c) W ∧
      OpensTo starkModel sys a.proof.active a.proof.logDegrees a.proof
        (byteZetaSingleK key sys lb a) W := by
    obtain ⟨W, hWb, hWo⟩ := hex
    exact ⟨W, (hball W).mpr hWb, hζ.symm ▸ hWo⟩
  obtain ⟨hWb, hWo⟩ := openSelect_spec (hdr := singleHeader a) hexB
  obtain ⟨hfw, huniq⟩ := hW _ ((hball _).mp hWb) (hζ ▸ hWo)
  refine ⟨Cryptix.CertiFRI.Exec.Stark.fieldWitness_of_oneShardFieldWitness hpreOk (hdr := singleHeader a)
    rfl hfw, hWb, hWo, fun U hUb hev => ?_⟩
  exact huniq U ((inShardBall01_congr hs1 h3).mp hUb) (fun i j => hζ ▸ hev i j)

/-! ## Generic tight byte-level lifts under `shapeOkWith qlog` -/

theorem verifyCompactSingleBytesOfWith_knowledge_keyed_field_tight
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {θ : ℝ} {L : ℕ}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = true) (hcapP : 0 < P.fri.maxLogArity) (hqnP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f
                  (attempt out.1) = true) ∧
              CoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
              ¬ GoodValidSingleUWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds T l
                  (attempt out.1))
          (experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
            adv attempt) [] ≤
          (Qs + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldValidSingleU k₀ sys T P.bounds θ l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  have hN1 : N = ByteQueries.byteBatchQueries sys.fri.numQueries 1 := by simp only [N, hshards1]
  have hSQ1 : SQ = shardQueriesPrunedSponge sys P.bounds.toBounds 32 := by
    simp only [SQ, hshards1, one_mul]
  rw [hN1, hSQ1]
  clear hN1 hSQ1
  set N₁ := ByteQueries.byteBatchQueries sys.fri.numQueries 1
  set SQ₁ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulSingleWith (qlog := qlog) P k₀ sys T hma
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE => hf ?_).trans ?_
    · obtain ⟨⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedSingleCheckOf_of_verifyCompactSingleBytesOfWith (qlog := qlog) P k₀ sys T
        hdec hsys (root_of_keyedExperiment k₀ sys T hout G hG) hacc).2.1
    rw [prob_false]; exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqnP
  have hadvK := queryBound_keyedAdversary k₀ sys T hadv
  let attempt : Digest × A → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
      (output p.2).2)
  have hκ : ∀ x, transcriptLoad .v6Single 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Single 2 x; omega
  have hM : (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt).QueryCost
      (fun x => transcriptLoad .v6Single 2 x + 9) (tightQueries 1 NT N₁ Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Single 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      (queryCost_keyedAdversaryS k₀ sys T hadv hload) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Single (singleGrammarFam P k₀ sys) s₀
    (prefixDigest (singleGrammarFam P k₀ sys).initBytes)
    (fun f a => singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f a)
    (FixedAcceptsSingleWith (qlog := qlog) P k₀ sys T)
    (fixedSingleSoundMWith (qlog := qlog) P k₀ sys T hNp (le_max_left _ _) le_rfl s₀)
  have hstep : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Single 2 x + 9) :=
    fun s _ x => queryBound_simStep_load (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) (W := DigestWords.digestWords) .v6Single
      (singleGrammarFam P k₀ sys) (singleGrammarFam_parsesBytes P k₀ sys) s₀ s x
  have hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 :=
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Single _ s₀ s x
  let cont : (Digest × A) × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
        (sys.fri.numQueries + 1) 64) (((Digest × A) × Log ByteAns) × Bool) :=
    fun a => experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
      (.pure a) (fun p => attempt p.1)
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  let E : Log ByteAns → Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop :=
    fun l a => ¬ ExtractedFieldValidSingleU k₀ sys T P.bounds θ l a.1 a.2
  have hmain := prob_byteExperiment_le_hybridLossCost_log S hstep hv hfaith
    (keyedAdversary k₀ sys T adv) hadvK attempt hM E cont hcont
  have hsimQ := S.queryBound_adversaryLog_of_cost hstep attempt hM
  have hsimS := S.queryBoundOn_adversaryLog hsq hv.queryBound hadvK attempt
  have hideal' := hideal hf hsimQ hsimS (fun p => attempt p.1)
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt).bind cont =
      experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt)
        (fun p => attempt p.1) := rfl
  rw [hexp] at hmain
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
          (output out.1.2).1 (output out.1.2).2 = true) ∧
        E l (attempt out.1)) →
      out.2 = true ∧ E l (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hE⟩
    obtain ⟨hchk, -⟩ := fixedSingleCheckOf_of_verifyCompactSingleBytesOfWith (qlog := qlog)
      P k₀ sys T hdec hsys (root_of_keyedExperiment k₀ sys T hout G hG) hacc
    exact ⟨(byteExperiment_accepts hv _ _ hout G hG).trans hchk, hE⟩
  refine (prob_mono_of_outcome hred).trans (hmain.trans ?_)
  have hcontE : prob (fun out L'' =>
        (∃ f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
            (sys.fri.numQueries + 1) 64 x,
          (∀ x y, L''.dlookup x = some y → f x = y) ∧
          singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f
            (attempt out.1.1) = true) ∧
        ∃ s l2 L, S.Inv out.1.2 s l2 ∧
          CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2 ∧
          KeysIn L l2 ∧
          ¬ HybridBad (prefixDigest (singleGrammarFam P k₀ sys).initBytes) out.1.2 ∧
          ¬ SpongeBad s₀ L ∧ L <+: L'' ∧
          FixedAcceptsSingleWith (qlog := qlog) P k₀ sys T out.1.2 (attempt out.1.1) ∧
          VerifierAccepts (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) out.1.2
            (attempt out.1.1) ∧
          E out.1.2 (attempt out.1.1))
      (experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt)
        (fun p => attempt p.1)) [] ≤
      prob (fun out l =>
          (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
              (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ starkModel sys T f
                (attempt out.1.1) = true) ∧
            CoveredPruned P.bounds.toBounds (attempt out.1.1).2 ∧
            ¬ GoodValidSingleUWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds T l
                (attempt out.1.1))
        (experimentTensorMultiFixedSingle s₀ starkModel sys T (hf ▸ hcapP) P.bounds.toBounds
          (S.adversaryLog verifyM (keyedAdversary k₀ sys T adv) attempt)
          (fun p => attempt p.1)) [] := by
    refine prob_mono (fun out L'' h => ?_) _ _
    obtain ⟨⟨f, hfL'', hfacc⟩, s, l2, L, hinv, hco, hkeys, hb, hb', hpre, haccS, hvacc, hE⟩ := h
    have hcov : CoveredPruned P.bounds.toBounds (attempt out.1.1).2 := by
      have hV := hvacc (fun x => (out.1.2.dlookup x).getD default) (fun x y hxy => by simp [hxy])
      simp only [fixedSingleCheckOfWith, Bool.and_eq_true] at hV
      exact singleCovered_of_singleCheckOfWith (qlog := qlog) hV.2
    refine ⟨⟨f, hfL'', hfacc⟩, hcov, fun hgood => hE ?_⟩
    obtain ⟨hnoHit, hall⟩ := hgood
    obtain ⟨hpre', hex, hW⟩ := hall f hfL'' hfacc
    have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y hxy =>
      hfL'' x y (dlookup_of_prefix hxy hpre)
    have hz := byteZetaSingleU_eq_zetaOfSingleTensorMultiWith (qlog := qlog) (T := T) hNp
      (le_max_left _ _) s₀ hinv hco hb hb' haccS f hfL
    exact extractedFieldValidSingleU_of_goodValidWith hinv hco hkeys haccS hnoHit hpre hqn0
      hpre' hz hex hW
  exact (add_le_add (hcontE.trans hideal') le_rfl).trans le_rfl

theorem verifyCompactSingleBytesOfWith_knowledge_noFixed_field_tight
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    {θ : ℝ} {L : ℕ}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hshards1 : P.bounds.shards = 1) (hma : P.multiArity = true)
    (hcapP : 0 < P.fri.maxLogArity) (hqnP : 0 < P.fri.numQueries)
    (hnum : Admissible.numericOk Goldilocks.order 3 L P.bounds sys = true) (s₀ : Digest)
    (hideal : ∀ (hf : sys.fri = P.fri) {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
        (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f
                  (attempt out.1) = true) ∧
              CoveredPruned P.bounds.toBounds (attempt out.1) ∧
              ¬ GoodValidSingleKWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds
                  (emptyTrace sys) l (attempt out.1))
          (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
            P.bounds.toBounds adv attempt) [] ≤
          (Qs + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
            3 * ((Q + shardQueriesPrunedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) ^ 2 /
              (2 * Fintype.card Digest)) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier
        (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k)
                  (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldValidSingleK k sys (emptyTrace sys) P.bounds θ l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  have hN1 : N = ByteQueries.byteBatchQueries sys.fri.numQueries 1 := by simp only [N, hshards1]
  have hSQ1 : SQ = shardQueriesPrunedSponge sys P.bounds.toBounds 32 := by
    simp only [SQ, hshards1, one_mul]
  rw [hN1, hSQ1]
  clear hN1 hSQ1
  set N₁ := ByteQueries.byteBatchQueries sys.fri.numQueries 1
  set SQ₁ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulSingleWith (qlog := qlog) hma k sys
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨verifyM, hv, fun A adv Q W hadv hload output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => hf ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      exact (verifyCompactSingleBytesOf_singleCheckWith (qlog := qlog) hdec hks hacc).1
    rw [prob_false]; exact tightBoundE_nonneg (by positivity) _ _ _ _ _ _
  have hqn0 : 0 < sys.fri.numQueries := hf ▸ hqnP
  let attempt : A → SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun a => compactSingleOf k.compactShape (output a).1 (output a).2
  have hκ : ∀ x, transcriptLoad .v6Single 2 x + 9 ≤ 1 + 10 :=
    fun x => by have := transcriptLoad_le .v6Single 2 x; omega
  have hM : (byteExperiment verifyM (adv (encodeKey k)) attempt).QueryCost
      (fun x => transcriptLoad .v6Single 2 x + 9) (tightQueries 1 0 N₁ Q W) :=
    (queryCost_byteExperiment (κ := fun x => transcriptLoad .v6Single 2 x + 9)
      (fun a => (hv.queryBound a).queryCost hκ)
      ((hload (encodeKey k)).add ((hadv (encodeKey k)).queryCost (fun _ => le_rfl))) attempt).mono
      (le_of_eq (by unfold tightQueries; ring))
  let S := simulator (fslots := max 32 (fslotsBound sys 3)) (slots := sys.fri.numQueries + 1)
    DigestWords.digestWords .v6Single (singleGrammar P k sys) s₀
    (prefixDigest (singleGrammar P k sys).initBytes)
    (fun f a => verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f a)
    (StrictAcceptsSingleWith (qlog := qlog) P k sys)
    (singleSoundWith (qlog := qlog) hNp (le_max_left _ _) le_rfl s₀)
  have hstep : ∀ s l x, (S.step s l x).QueryBound (transcriptLoad .v6Single 2 x + 9) :=
    fun s _ x => queryBound_simStep_load (fslots := max 32 (fslotsBound sys 3))
      (slots := sys.fri.numQueries + 1) (W := DigestWords.digestWords) .v6Single
      (singleGrammar P k sys) (singleGrammar_parsesBytes P k sys) s₀ s x
  have hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 :=
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Single _ s₀ s x
  let cont : A × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
        (sys.fri.numQueries + 1) 64) ((A × Log ByteAns) × Bool) :=
    fun a => experimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP)
      P.bounds.toBounds (.pure a) (fun p => attempt p.1)
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    exact outcome_bind_pure_fst h₂
  let E : Log ByteAns → SAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop :=
    fun l a => ¬ ExtractedFieldValidSingleK k sys (emptyTrace sys) P.bounds θ l a
  have hmain := prob_byteExperiment_le_hybridLossCost_log S hstep hv hfaith
    (adv (encodeKey k)) (hadv (encodeKey k)) attempt hM E cont hcont
  have hsimQ := S.queryBound_adversaryLog_of_cost hstep attempt hM
  have hsimS := S.queryBoundOn_adversaryLog hsq hv.queryBound (hadv (encodeKey k)) attempt
  have hideal' := hideal hf hsimQ hsimS (fun p => attempt p.1)
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : (S.adversaryLog verifyM (adv (encodeKey k)) attempt).bind cont =
      experimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (adv (encodeKey k)) attempt) (fun p => attempt p.1) := rfl
  rw [hexp] at hmain
  have hred : ∀ out l, Outcome (byteExperiment verifyM (adv (encodeKey k)) attempt) [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
          (output out.1).2 = true) ∧
        E l (attempt out.1)) →
      out.2 = true ∧ E l (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hE⟩
    obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheckWith (qlog := qlog) hdec hks hacc
    exact ⟨(byteExperiment_accepts hv _ _ hout G hG).trans hchk, hE⟩
  refine (prob_mono_of_outcome hred).trans (hmain.trans ?_)
  have hcontE : prob (fun out L'' =>
        (∃ f : ∀ x, ByteLinkHybrid.IdealAns (max 32 (fslotsBound sys 3))
            (sys.fri.numQueries + 1) 64 x,
          (∀ x y, L''.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f
            (attempt out.1.1) = true) ∧
        ∃ s l2 L, S.Inv out.1.2 s l2 ∧
          CoordsOf (idealCoords (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64) L l2 ∧
          KeysIn L l2 ∧
          ¬ HybridBad (prefixDigest (singleGrammar P k sys).initBytes) out.1.2 ∧
          ¬ SpongeBad s₀ L ∧ L <+: L'' ∧
          StrictAcceptsSingleWith (qlog := qlog) P k sys out.1.2 (attempt out.1.1) ∧
          VerifierAccepts (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof)
            out.1.2 (attempt out.1.1) ∧
          E out.1.2 (attempt out.1.1))
      (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP) P.bounds.toBounds
        (S.adversaryLog verifyM (adv (encodeKey k)) attempt) (fun p => attempt p.1)) [] ≤
      prob (fun out l =>
          (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
              (max 32 (fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ starkModel sys f
                (attempt out.1.1) = true) ∧
            CoveredPruned P.bounds.toBounds (attempt out.1.1) ∧
            ¬ GoodValidSingleKWith (qlog := qlog) s₀ starkModel sys θ P.bounds.toBounds
                (emptyTrace sys) l (attempt out.1.1))
        (experimentTensorMultiStarkPrunedSponge s₀ starkModel sys (hf ▸ hcapP) P.bounds.toBounds
          (S.adversaryLog verifyM (adv (encodeKey k)) attempt) (fun p => attempt p.1)) [] := by
    refine prob_mono (fun out L'' h => ?_) _ _
    obtain ⟨⟨f, hfL'', hfacc⟩, s, l2, L, hinv, hco, hkeys, hb, hb', hpre, haccS, hvacc, hE⟩ := h
    have hcov : CoveredPruned P.bounds.toBounds (attempt out.1.1) := by
      have hV := hvacc (fun x => (out.1.2.dlookup x).getD default) (fun x y hxy => by simp [hxy])
      exact singleCovered_of_singleCheckOfWith (qlog := qlog) hV
    refine ⟨⟨f, hfL'', hfacc⟩, hcov, fun hgood => hE ?_⟩
    obtain ⟨hnoHit, hall⟩ := hgood
    obtain ⟨hpre', hex, hW⟩ := hall f hfL'' hfacc
    have hfL : ∀ x y, L.dlookup x = some y → f x = y := fun x y hxy =>
      hfL'' x y (dlookup_of_prefix hxy hpre)
    have hz := byteZetaSingleK_eq_zetaOfSingleTensorMultiWith (qlog := qlog) hNp
      (le_max_left _ _) s₀ hinv hco hb hb' haccS f hfL
    exact extractedFieldValidSingleK_of_goodValidWith hinv hco hkeys haccS hnoHit hpre hqn0
      hpre' hz hex hW
  refine (add_le_add (hcontE.trans hideal') le_rfl).trans ?_
  exact le_of_eq (by
    unfold tightBoundE tightQueries
    simp only [Nat.zero_add, Nat.add_zero]
    rfl)

/-! ## 124.1-bit arithmetic discharge helpers -/

private theorem single_tightE_bits_124_1_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hks : (keyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOk sys T = true) (hshards1 : P.bounds.shards = 1) (Q W : ℕ) :
    min 1 (tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1
        (fixedRootQueries starkModel sys T)
        (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
        (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      (((fixedRootQueries starkModel sys T + Q) +
          (fixedRootQueries starkModel sys T +
            ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ (124.1 : ℝ) := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
    (numQueries_lt_of_keyWith_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds (fixedRootQueries starkModel sys T) hS
  exact tightBoundE_bits_124_1 1 _ _ _ Q W (by decide) hN hSQ

private theorem single_tightE_bits_124_1_noFixed {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hks : k.toSystem = some sys) (hshards1 : P.bounds.shards = 1)
    (Q W : ℕ) :
    min 1 (tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0
        (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
        (P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q W) ≤
      ((Q + ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards + W : ℕ) : ℝ) /
        2 ^ (124.1 : ℝ) := by
  have hS : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hN := two_nt_add_byteBatchQueries_le_pow48 (Nat.zero_le _) hS
    (numQueries_lt_of_toSystem hw hks)
  have hSQ := unpinnedSQ_le_two_mul sys P.bounds 0 hS
  have h := tightBoundE_bits_124_1 1 0 _ _ Q W (by decide) hN hSQ
  simpa only [Nat.zero_add] using h

end CoreSingle

/-! ## Generic `qlog`-parameterized EP1 preset theorems (`ep1Balanced`, `ep1UltraZk`, `ep1Fast`) -/

section Ep1With

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_field_base_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_keyed_field_tight (qlog := qlog) (θ := 77 / 256)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBBalanced := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorFixedMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (77 / 256) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) (by show 1 ≤ P.bounds.shards; omega) hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBBalanced]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced
            (sys.withFixedCommit d) hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidSingleU_of_fieldWith (qlog := qlog) hdec hsys hma hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_keyed_field_tight (qlog := qlog) (θ := 77 / 256)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBBalanced := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorFixedMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (77 / 256) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) (by show 1 ≤ P.bounds.shards; omega) hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBBalanced]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced
            (sys.withFixedCommit d) hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidSingleU_of_fieldWith (qlog := qlog) hdec hsys hma hθ
        hkey hstmt hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier
        (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k)
                  (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_noFixed_field_tight (qlog := qlog) (θ := 77 / 256)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBBalanced := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorSysMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (77 / 256) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) (by show 1 ≤ P.bounds.shards; omega) hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBBalanced]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced sys hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidSingleK_of_fieldWith (qlog := qlog) hdec hks hma hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_base_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier
        (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k)
                  (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_noFixed_field_tight (qlog := qlog) (θ := 77 / 256)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBBalanced := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorSysMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (77 / 256) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) (by show 1 ≤ P.bounds.shards; omega) hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBBalanced]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced sys hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 77 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 77 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidSingleK_of_fieldWith (qlog := qlog) hdec hks hma hθ
        hkey hstmt hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_keyed_field_tight (qlog := qlog) (θ := 37 / 128)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 31 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorFixedMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (37 / 128) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide))
          (by show 1 ≤ P.bounds.shards; omega) hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.ultraCompact400KBZk]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk
            (sys.withFixedCommit d) hfriS _ htwo v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 10 hB hG hC hZ
            (sepBound_of_le (m := 27) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidSingleU_of_fieldWith (qlog := qlog) hdec hsys hma hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_keyed_field_tight (qlog := qlog) (θ := 37 / 128)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 31 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorFixedMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (37 / 128) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide))
          (by show 1 ≤ P.bounds.shards; omega) hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.ultraCompact400KBZk]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk
            (sys.withFixedCommit d) hfriS _ htwo v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 10 hB hG hC hZ
            (sepBound_of_le (m := 27) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidSingleU_of_fieldWith (qlog := qlog) hdec hsys hma hθ
        hkey hstmt hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier
        (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k)
                  (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_noFixed_field_tight (qlog := qlog) (θ := 37 / 128)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 31 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorSysMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (37 / 128) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide))
          (by show 1 ≤ P.bounds.shards; omega) hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.ultraCompact400KBZk]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk sys hfriS _ htwo v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 10 hB hG hC hZ
            (sepBound_of_le (m := 27) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidSingleK_of_fieldWith (qlog := qlog) hdec hks hma hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_base_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier
        (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k)
                  (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_noFixed_field_tight (qlog := qlog) (θ := 37 / 128)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 31 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorSysMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (37 / 128) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo.trans (by decide))
          (by show 1 ≤ P.bounds.shards; omega) hN (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.ultraCompact400KBZk]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk sys hfriS _ htwo v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 10 hB hG hC hZ
            (sepBound_of_le (m := 27) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 37 / 128 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 37 / 128 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidSingleK_of_fieldWith (qlog := qlog) hdec hks hma hθ
        hkey hstmt hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_field_base_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_keyed_field_tight (qlog := qlog) (θ := 79 / 256)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBFast := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorFixedMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (79 / 256) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) (by show 1 ≤ P.bounds.shards; omega) hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBFast]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast
            (sys.withFixedCommit d) hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidSingleU_of_fieldWith (qlog := qlog) hdec hsys hma hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_base_unique_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k₀ sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_keyed_field_tight (qlog := qlog) (θ := 79 / 256)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBFast := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorFixedMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (79 / 256) P.bounds.toBounds T hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) (by show 1 ≤ P.bounds.shards; omega) hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBFast]; omega) (by decide)
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast
            (sys.withFixedCommit d) hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hT hadv hadvS attempt)
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidSingleU_of_fieldWith (qlog := qlog) hdec hsys hma hθ
        hkey hstmt hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_field_base_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier
        (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k)
                  (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_noFixed_field_tight (qlog := qlog) (θ := 79 / 256)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBFast := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorSysMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (79 / 256) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) (by show 1 ≤ P.bounds.shards; omega) hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBFast]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast sys hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedFieldPlainBaseValidSingleK_of_fieldWith (qlog := qlog) hdec hks hma hθ
        hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_base_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier
        (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k)
                  (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hma : P.multiArity = true := by unfold Profile.multiArity; rw [hfri]; decide
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesOfWith_knowledge_noFixed_field_tight (qlog := qlog) (θ := 79 / 256)
      hw hck hks hshards1 hma (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
      (fun hf _ _ _ _ hadv hadvS attempt =>
        have hfriS : sys.fri = FriParams.compact400KBFast := hf.trans hfri
        have hlb : sys.fri.logBlowup = 4 := by rw [hfriS]; rfl
        have htwo : sys.maxLogDegree + 4 ≤ 32 := by
          rw [Key.toSystem_maxLogDegree hks, hfriS]; decide
        knowledge_singleTensorSysMulti_all_sqWith (qlog := qlog) s₀ starkModel sys
          (hf ▸ (by rw [hfri]; decide)) (79 / 256) P.bounds.toBounds (emptyTrace sys) hplain
          Fp3Model.two_ne_zero hfixed hheightOk (by rw [hlb]; exact htwo) (by show 1 ≤ P.bounds.shards; omega) hN
          (Fp3Model.natCast_inj_le hNp) (by omega) (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) (by positivity)
          (le_max_right _ _) le_rfl (by rw [hfriS]; exact Nat.zero_le _)
          (by rw [hfriS]; dsimp only [FriParams.compact400KBFast]; omega) (by decide)
          (fun v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast sys hfriS _ v hs)
          (roundErrJ1O_le_128_of sys P.bounds.toBounds 8 hB hG hC hZ
            (sepBound_of_le (m := 28) (by omega) (by norm_num [Goldilocks.order])))
          (by positivity) hnf hadv hadvS attempt)
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  have hθ : (1 : ℝ) < 79 / 256 * 2 ^ P.fri.logBlowup := by
    rw [hfri]; show (1 : ℝ) < 79 / 256 * 2 ^ 4; norm_num
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv' => hE.2 (hE.1.elim fun _ hG =>
      extractedPlainBaseValidSingleK_of_fieldWith (qlog := qlog) hdec hks hma hθ
        hkey hstmt hplainC hT hG.2 hv')⟩) _ _).trans (hb A adv Q W hadv hload output)⟩

/-! ### Checked wrappers under `keyChecksOneShardImported` and `keyChecksOneShardNoFixed` -/

private theorem checked_imported_wrap {qlog : Circuit Goldilocks → ℕ} {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {θ : ℝ}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1) (hT : fixedTraceOk sys T = true)
    (htight :
      let N := ByteQueries.byteBatchQueries (sys.withFixedCommit default).fri.numQueries P.bounds.shards
      let NT := fixedRootQueries starkModel (sys.withFixedCommit default) T
      let SQ := P.bounds.shards * shardQueriesPrunedSponge (sys.withFixedCommit default) P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier
          (fixedSingleCheckOfWith (qlog := qlog) P k (sys.withFixedCommit default) T) (NT + N)
          verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ ExtractedFieldPlainBaseValidSingleU k (sys.withFixedCommit default) T P.bounds θ
                  l out.1.1
                  (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                    (output out.1.2).2))
              (byteExperiment verifyM (keyedAdversary k (sys.withFixedCommit default) T adv)
                fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W) :
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k sys T P.bounds θ l out.1.1
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) := by
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hsysD : (keyWith k default).toSystem = some (sys.withFixedCommit default) :=
    toSystem_keyWith hks hroot default
  refine ⟨hkd, ?_, fun verifyM adv attempt out l hout hG => ?_,
    fun G c p => verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog) (hdec.trans hdec'.symm) c p,
    ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot k sys T hout hG, hkd]
  · obtain ⟨verifyM, hv, hb⟩ := htight
    exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
      prob_le_of_min_le (hb A adv Q W hadv hload output)
        (single_tightE_bits_124_1_keyed hw hsysD hT hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1With
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balanced vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]; exact hck
  have htight := verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_field_base_tightWith
    (qlog := qlog) (sys := sys.withFixedCommit default) hw hck'
    (toSystem_keyWith hks hroot default) hT hs1 (Preset.friOk_balanced hfri) hadm hnum (hpl rfl)
    default
  exact ⟨k, sys, hdec, hks, checked_imported_wrap hdec hw hck hks hroot hs1 hT htight⟩

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1With
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZk vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]; exact hck
  have htight := verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tightWith
    (qlog := qlog) (sys := sys.withFixedCommit default) hw hck'
    (toSystem_keyWith hks hroot default) hT hs1 (Preset.friOk_ultraZk hfri) hadm hnum (hpl rfl)
    default
  exact ⟨k, sys, hdec, hks, checked_imported_wrap hdec hw hck hks hroot hs1 hT htight⟩

theorem verifyCompactSingleBytes_knowledge_ep1Fast_checked_plain_field_base_bits_124_1With
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fast vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N)
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]; exact hck
  have htight := verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_field_base_tightWith
    (qlog := qlog) (sys := sys.withFixedCommit default) hw hck'
    (toSystem_keyWith hks hroot default) hT hs1 (Preset.friOk_fast hfri) hadm hnum (hpl rfl)
    default
  exact ⟨k, sys, hdec, hks, checked_imported_wrap hdec hw hck hks hroot hs1 hT htight⟩

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1With
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray} {k : Key}
    (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balanced k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier
        (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k)
                  (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tightWith (qlog := qlog)
      hw hck hks hnf hs1 (Preset.friOk_balanced hfri) hadm hnum (hpl rfl) default
  exact ⟨sys, hks, fun G c p => verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)
      (hdec.trans hdec'.symm) c p,
    verifyM, hv, fun A adv Q W hadv hload output =>
      prob_le_of_min_le (hb A adv Q W hadv hload output)
        (single_tightE_bits_124_1_noFixed hw hks hs1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1With
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray} {k : Key}
    (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZk k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier
        (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k)
                  (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_tightWith (qlog := qlog)
      hw hck hks hnf hs1 (Preset.friOk_ultraZk hfri) hadm hnum (hpl rfl) default
  exact ⟨sys, hks, fun G c p => verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)
      (hdec.trans hdec'.symm) c p,
    verifyM, hv, fun A adv Q W hadv hload output =>
      prob_le_of_min_le (hb A adv Q W hadv hload output)
        (single_tightE_bits_124_1_noFixed hw hks hs1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1With
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {vkBytes : ByteArray} {k : Key}
    (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fast k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier
        (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k)
                  (output out.1).1 (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_field_base_tightWith (qlog := qlog)
      hw hck hks hnf hs1 (Preset.friOk_fast hfri) hadm hnum (hpl rfl) default
  exact ⟨sys, hks, fun G c p => verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)
      (hdec.trans hdec'.symm) c p,
    verifyM, hv, fun A adv Q W hadv hload output =>
      prob_le_of_min_le (hb A adv Q W hadv hload output)
        (single_tightE_bits_124_1_noFixed hw hks hs1 Q W)⟩

end Ep1With

/-! ## Shipped `Profile.verifyCompactSingleBytes` knowledge soundness (tight and 124.1-bit) -/

section ShippedCompactSingle

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_field_base_tightWith
    (qlog := quotientLog) hw hck hks hT hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_field_base_tight hw hck hks hT
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tightWith
    (qlog := quotientLog) hw hck hks hT hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tight hw hck hks hT
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tightWith
    (qlog := quotientLog) hw hck hks hnf hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_base_tightWith
    (qlog := quotientLog) hw hck hks hnf hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balanced vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=
  by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1With
    (qlog := quotientLog) hchk

theorem verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balanced k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=
  by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1With
    (qlog := quotientLog) hdec hchk

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tightWith
    (qlog := quotientLog) hw hck hks hT hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tight hw hck hks hT
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_tightWith
    (qlog := quotientLog) hw hck hks hT hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_tight hw hck hks hT
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_tightWith
    (qlog := quotientLog) hw hck hks hnf hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_base_tightWith
    (qlog := quotientLog) hw hck hks hnf hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZk vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=
  by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1With
    (qlog := quotientLog) hchk

theorem verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZk k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=
  by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1With
    (qlog := quotientLog) hdec hchk

theorem verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_field_base_tightWith
    (qlog := quotientLog) hw hck hks hT hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_field_base_tight hw hck hks hT
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_base_unique_tightWith
    (qlog := quotientLog) hw hck hks hT hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_base_unique_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_base_unique_tight hw hck hks hT
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_field_base_tightWith
    (qlog := quotientLog) hw hck hks hnf hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_base_tightWith
    (qlog := quotientLog) hw hck hks hnf hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytes_knowledge_ep1Fast_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fast vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=
  by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_knowledge_ep1Fast_checked_plain_field_base_bits_124_1With
    (qlog := quotientLog) hchk

theorem verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fast k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=
  by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1With
    (qlog := quotientLog) hdec hchk

end ShippedCompactSingle

/-! ## Weak `Profile.verifyCompactSingleBytesWeak` knowledge soundness (tight and 124.1-bit) -/

section WeakCompactSingle

theorem verifyCompactSingleBytesWeak_knowledge_ep1Balanced_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_field_base_tightWith
    (qlog := fun _ => 0) hw hck hks hT hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1Balanced_keyed_plain_field_base_tight hw hck hks hT
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1Balanced_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tightWith
    (qlog := fun _ => 0) hw hck hks hT hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1Balanced_keyed_plain_base_unique_tight hw hck hks hT
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1Balanced_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tightWith
    (qlog := fun _ => 0) hw hck hks hnf hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1Balanced_noFixed_plain_field_base_tight hw hck hks
      hnf hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1Balanced_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_base_tightWith
    (qlog := fun _ => 0) hw hck hks hnf hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1Balanced_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1Balanced_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balanced vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k sys T P.bounds (77 / 256) l out.1.1
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=


  verifyCompactSingleBytes_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1With
    (qlog := fun _ => 0) hchk

theorem verifyCompactSingleBytesWeak_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balanced k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=


  verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1With
    (qlog := fun _ => 0) hdec hchk

theorem verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tightWith
    (qlog := fun _ => 0) hw hck hks hT hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_keyed_plain_field_base_tight hw hck hks hT
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_tightWith
    (qlog := fun _ => 0) hw hck hks hT hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_keyed_plain_base_unique_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_keyed_plain_base_unique_tight hw hck hks hT
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_tightWith
    (qlog := fun _ => 0) hw hck hks hnf hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_noFixed_plain_field_base_tight hw hck hks
      hnf hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_plain_base_tightWith
    (qlog := fun _ => 0) hw hck hks hnf hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZk vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k sys T P.bounds (37 / 128) l out.1.1
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=


  verifyCompactSingleBytes_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1With
    (qlog := fun _ => 0) hchk

theorem verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZk k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=


  verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1With
    (qlog := fun _ => 0) hdec hchk

theorem verifyCompactSingleBytesWeak_knowledge_ep1Fast_keyed_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_field_base_tightWith
    (qlog := fun _ => 0) hw hck hks hT hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1Fast_keyed_plain_field_base_tight hw hck hks hT
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1Fast_keyed_plain_base_unique_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Fast_keyed_plain_base_unique_tightWith
    (qlog := fun _ => 0) hw hck hks hT hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1Fast_keyed_plain_base_unique_bits_124_1
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k₀ sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleU k₀ sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N NT
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1Fast_keyed_plain_base_unique_tight hw hck hks hT
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_keyed hw hks hT hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1Fast_noFixed_plain_field_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_field_base_tightWith
    (qlog := fun _ => 0) hw hck hks hnf hshards1 hfri hadm hnum hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1Fast_noFixed_plain_field_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1Fast_noFixed_plain_base_tight
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W :=
  verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_plain_base_tightWith
    (qlog := fun _ => 0) hw hck hks hnf hshards1 hfri hadm hnum hkey hstmt hplainC s₀

theorem verifyCompactSingleBytesWeak_knowledge_ep1Fast_noFixed_plain_base_bits_124_1
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ) := by
  intro N
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyCompactSingleBytesWeak_knowledge_ep1Fast_noFixed_plain_base_tight hw hck hks hnf
      hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (single_tightE_bits_124_1_noFixed hw hks hshards1 Q W)⟩

theorem verifyCompactSingleBytesWeak_knowledge_ep1Fast_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fast vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T)
        (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleU k sys T P.bounds (79 / 256) l out.1.1
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2))
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=


  verifyCompactSingleBytes_knowledge_ep1Fast_checked_plain_field_base_bits_124_1With
    (qlog := fun _ => 0) hchk

theorem verifyCompactSingleBytesWeak_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fast k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidSingleK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ (124.1 : ℝ)) :=


  verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1With
    (qlog := fun _ => 0) hdec hchk

end WeakCompactSingle

end Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract
