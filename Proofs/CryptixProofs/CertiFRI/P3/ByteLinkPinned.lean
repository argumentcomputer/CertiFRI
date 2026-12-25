import CryptixProofs.CertiFRI.P3.ByteLinkSoundness
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinned
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedCovered
import CryptixProofs.CertiFRI.P3.ByteLinkHybrid
import CryptixProofs.CertiFRI.P3.ByteQueriesPinned
import Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak

/-!
# The pinned byte-level verifier against a byte-level oracle

The soundness theorems of the pinned batch verifier
(`P3/GoldilocksExt3JohnsonPinned.lean`) are about the modelled verifier
`batchPinnedPrunedSpongeAccepts`: Merkle hashers and a sponge challenger answered by an ideal
oracle on field-level queries. The executable entry point is `Profile.verifyBytesPinned`, which
decodes wire bytes and hashes with keyed BLAKE3. This file connects the two as far as it is
proved, and names what is not.

## What is proved

* `ByteOracle.verifyBatchPinnedOf`: `Stark.verifyBatchPinned` (either arity) with every keyed
  BLAKE3 evaluation answered by an oracle `G`; `verifyBatchPinnedOf_keyedDigest`: at
  `G = keyedDigest` it is the executable pinned verifier.
* `Profile.verifyBytesPinnedOf P G`: `Profile.verifyBytesPinned` with keyed BLAKE3 answered by
  `G`; `Profile.verifyBytesPinnedOf_keyedDigest`: at `G = keyedDigest` it is
  `Profile.verifyBytesPinned`.
* `Profile.verifyBytesPinnedOf_accepts`: acceptance against any `G` decodes the key, the claims
  and the batch, fixes the system to the key's pinned system with the profile's FRI parameters,
  gives `BatchCoveredPinned` (size bounds and row budgets) and acceptance by the byte-level
  pinned STARK verifier after the profile's preamble checks.
* `verifyBytesPinned_soundness_v6_569`: the byte-level statement for binary profiles at
  `(logBlowup 2, ≥ 128 queries, query proof of work 20)`, from the link below and the
  checked ideal-model theorem `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checked`.
* `pinnedQueryCount`: the pinned byte-level check is computed with at most
  `pinnedBatchQueries q S = 2304 + S · (50721 + 6985 q)` queries (`P3/ByteQueriesPinned.lean`).
* `byteLinkObligationPinned_of_simulation`: the link from that query count and a transcript
  simulator, with `Q' Q = c · (Q + N)` and
  `ε Q = (Q + N)(Q + N - 1) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, `M = c · (Q + N)`, by the
  transcript hybrid (`P3/ByteLinkHybrid.lean`).
* `verifyBytesPinned_soundness_v6_569_of_simulation`: the byte-level statement from a
  transcript simulator alone.

## The link and what remains

`ByteLinkObligationPinned` is a reduction from the byte-level experiment (the adversary against a
byte-level oracle, then the pinned byte-level verifier) to the ideal pinned experiment
`batchExperimentPinnedSponge`, for the bad event of the theorem, with query bound `Q' Q` for the
reduced adversary and additive loss `ε Q`. It is proved from `PinnedTranscriptSimulation`, which
is not proved: a stateful simulator of the byte-level oracle by the field-level one that answers
every fresh query with a uniform digest at most `c` field-level queries each, and is sound on
good logs (acceptance by the byte-level check against every oracle agreeing with the byte-level
log gives acceptance by the ideal pinned verifier against every oracle agreeing with the
field-level log). The probability, the loss accounting and the query count are proved; the
simulator itself (the parser along the chain, the chunking into sponge steps, the coupling of the
ideal challenge to the byte digests through rejection sampling) is what
`docs/verified-128-bit-stark-design.md` (G6) describes.
-/

namespace Cryptix.CertiFRI.P3.ByteOracle

open Encoding

/-- The pinned batch verifier (`Stark.verifyBatchPinned`, binary or variable arity) with
Plonky3's pruned Merkle proofs and keyed BLAKE3 answered by `G`. -/
def verifyBatchPinnedOf (multiArity : Bool) (sep : DomainSep)
    (G : DomainSep.KeyedInput → Digest) (init : ChallengerState)
    (sys : Stark.System Goldilocks Digest)
    (pb : Stark.PinnedBatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) : Bool :=
  Stark.verifyBatchPinned multiArity (prunedMmcs (baseHasherOf sep G))
    (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys pb

/-- `verifyBatchPinnedOf`, with the shape check `shapeOkWith qlog`. -/
def verifyBatchPinnedOfWith (qlog : Stark.Circuit Goldilocks → ℕ) (multiArity : Bool)
    (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) (init : ChallengerState)
    (sys : Stark.System Goldilocks Digest)
    (pb : Stark.PinnedBatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) : Bool :=
  Stark.verifyBatchPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
    (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys pb

/-- `verifyBatchPinnedOf_keyedDigest`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBatchPinnedOf_keyedDigestWith {qlog : Stark.Circuit Goldilocks → ℕ}
    (multiArity : Bool) (sep : DomainSep)
    (init : ChallengerState) (sys : Stark.System Goldilocks Digest)
    (pb : Stark.PinnedBatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) :
    verifyBatchPinnedOfWith qlog multiArity sep keyedDigest init sys pb =
      Stark.verifyBatchPinnedWith qlog multiArity (prunedMmcs (baseHasherSep sep))
        (prunedMmcs (ext3HasherSep sep)) (challenger3Sep sep) init sys pb := by
  unfold verifyBatchPinnedOfWith
  rw [baseHasherOf_keyedDigest, ext3HasherOf_keyedDigest, challengerOf_keyedDigest]

/-- At the oracle `keyedDigest` the pinned byte-level verifier is the executable pinned
verifier. -/
theorem verifyBatchPinnedOf_keyedDigest (multiArity : Bool) (sep : DomainSep)
    (init : ChallengerState) (sys : Stark.System Goldilocks Digest)
    (pb : Stark.PinnedBatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) :
    verifyBatchPinnedOf multiArity sep keyedDigest init sys pb =
      Stark.verifyBatchPinned multiArity (prunedMmcs (baseHasherSep sep))
        (prunedMmcs (ext3HasherSep sep)) (challenger3Sep sep) init sys pb :=
  verifyBatchPinnedOf_keyedDigestWith (qlog := Stark.quotientLog) (multiArity := multiArity)
    (sep := sep) (init := init) (sys := sys) (pb := pb) ..

end Cryptix.CertiFRI.P3.ByteOracle

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.Exec.Stark Encoding

/-- `Profile.verifyBatchPinned_eq_keyedDigest`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem Profile.verifyBatchPinned_eq_keyedDigestWith {qlog : Circuit Goldilocks → ℕ}
    (P : Profile) (init : ChallengerState)
    (sys : System Goldilocks Digest) (pb : PinnedBatch) :
    P.verifyBatchPinnedWith qlog init sys pb =
      verifyBatchPinnedOfWith qlog P.multiArity .v6Batch keyedDigest init sys pb := by
  rw [(verifyBatchPinnedOf_keyedDigestWith (qlog := qlog))]
  unfold Profile.verifyBatchPinnedWith v6InputMmcs v6FriMmcs challenger3V6Batch
  cases P.multiArity <;> rfl

/-- `Profile.verifyBatchPinned` is the pinned byte-level verifier at `keyedDigest` in the `v6`
batch domain. -/
theorem Profile.verifyBatchPinned_eq_keyedDigest (P : Profile) (init : ChallengerState)
    (sys : System Goldilocks Digest) (pb : PinnedBatch) :
    P.verifyBatchPinned init sys pb =
      verifyBatchPinnedOf P.multiArity .v6Batch keyedDigest init sys pb :=
  Profile.verifyBatchPinned_eq_keyedDigestWith (qlog := Stark.quotientLog) (P := P) (init := init)
    (sys := sys) (pb := pb) ..

/-- `Profile.verifyBytesPinned` with keyed BLAKE3 answered by the oracle `G`: the same decoding,
key and profile checks and preamble checks, and the pinned STARK verifier against `G`. -/
def Profile.verifyBytesPinnedOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  if P.zk || !P.stage1Pinning then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toPinnedSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeMessages messagesBytes,
            decodeBatchPinned proofBytes with
          | some expected, some msgs, some pb =>
            P.pinnedPreambleChecks sys pb.batch
              && verifyBatchPinnedOf P.multiArity .v6Batch G (v6BatchInit key) sys pb
              && carriesStatement pb.batch expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false

/-- `Profile.verifyBytesPinnedOf`, with the shape check `shapeOkWith qlog`. -/
def Profile.verifyBytesPinnedOfWith (qlog : Circuit Goldilocks → ℕ) (P : Profile)
    (G : DomainSep.KeyedInput → Digest) (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    Bool :=
  if P.zk || !P.stage1Pinning then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toPinnedSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeMessages messagesBytes,
            decodeBatchPinned proofBytes with
          | some expected, some msgs, some pb =>
            P.pinnedPreambleChecks sys pb.batch
              && verifyBatchPinnedOfWith qlog P.multiArity .v6Batch G (v6BatchInit key) sys pb
              && carriesStatement pb.batch expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false

/-- `Profile.verifyBytesPinnedOf` is `Profile.verifyBytesPinnedOfWith quotientLog`. -/
theorem Profile.verifyBytesPinnedOf_eq_with (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
      P.verifyBytesPinnedOfWith quotientLog G vkBytes claimsBytes messagesBytes proofBytes :=
  rfl

/-- `Profile.pinnedBatchCheckOf`, with the shape check `shapeOkWith qlog`. -/
def Profile.pinnedBatchCheckOfWith (qlog : Circuit Goldilocks → ℕ) (P : Profile) (key : Key)
    (sys : System Goldilocks Digest) (G : DomainSep.KeyedInput → Digest) (pb : PinnedBatch) :
    Bool :=
  P.pinnedPreambleChecks sys pb.batch
    && verifyBatchPinnedOfWith qlog P.multiArity .v6Batch G (v6BatchInit key) sys pb

/-- `Profile.verifyBytesPinnedOf_keyedDigest`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem Profile.verifyBytesPinnedOf_keyedDigestWith {qlog : Circuit Goldilocks → ℕ}
    (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesPinnedOfWith qlog keyedDigest vkBytes claimsBytes messagesBytes proofBytes =
      P.verifyBytesPinnedWith qlog vkBytes claimsBytes messagesBytes proofBytes := by
  unfold Profile.verifyBytesPinnedOfWith Profile.verifyBytesPinnedWith
  simp only [(Profile.verifyBatchPinned_eq_keyedDigestWith (qlog := qlog))]
  rfl

/-- **At the keyed BLAKE3 digest, the pinned byte-level verifier of a profile is
`Profile.verifyBytesPinned`.** -/
theorem Profile.verifyBytesPinnedOf_keyedDigest (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesPinnedOf keyedDigest vkBytes claimsBytes messagesBytes proofBytes =
      P.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes :=
  Profile.verifyBytesPinnedOf_keyedDigestWith (qlog := Stark.quotientLog) (P := P)
    (vkBytes := vkBytes) (claimsBytes := claimsBytes) (messagesBytes := messagesBytes)
    (proofBytes := proofBytes) ..

/-- The byte-level check a pinned profile makes on a decoded batch for the key `key` with
system `sys`, against the oracle `G`: the preamble checks (size bounds, row budgets), then the
pinned STARK verifier. -/
def Profile.pinnedBatchCheckOf (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (G : DomainSep.KeyedInput → Digest) (pb : PinnedBatch) : Bool :=
  P.pinnedPreambleChecks sys pb.batch
    && verifyBatchPinnedOf P.multiArity .v6Batch G (v6BatchInit key) sys pb

/-- `Profile.verifyBytesPinnedOf_accepts`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem Profile.verifyBytesPinnedOf_acceptsWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesPinnedOfWith qlog G vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.zk = false ∧ P.stage1Pinning = true ∧ ∃ key sys expected msgs pb,
      decodeKey vkBytes = some key ∧ key.toPinnedSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs
        ∧ decodeBatchPinned proofBytes = some pb
        ∧ Exec.Stark.BatchCoveredPinned sys P.bounds.toBounds pb
        ∧ P.pinnedBatchCheckOfWith qlog key sys G pb = true
        ∧ batchClaims pb.batch = expected ∧ pb.batch.preamble.messages = msgs
        ∧ P.statementAdmitted sys expected msgs = true := by
  unfold Profile.verifyBytesPinnedOfWith at h
  cases hzk : P.zk <;> cases hp : P.stage1Pinning <;>
    simp only [hzk, hp, Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨rfl, rfl, ?_⟩
  cases hk : decodeKey vkBytes with
  | none => simp only [hk] at h; exact absurd h Bool.false_ne_true
  | some key =>
    simp only [hk] at h
    cases hs : key.toPinnedSystem with
    | none => simp only [hs] at h; exact absurd h Bool.false_ne_true
    | some sys =>
      simp only [hs] at h
      by_cases hf : sys.fri = P.fri
      · simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte] at h
        cases hc : decodeClaims claimsBytes with
        | none => simp only [hc] at h; exact absurd h Bool.false_ne_true
        | some expected =>
          cases hm : decodeMessages messagesBytes with
          | none => simp only [hc, hm] at h; exact absurd h Bool.false_ne_true
          | some msgs =>
          cases hb : decodeBatchPinned proofBytes with
          | none => simp only [hc, hm, hb] at h; exact absurd h Bool.false_ne_true
          | some pb =>
            simp only [hc, hm, hb, carriesStatement, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨⟨hpre, hv⟩, hcl, hml⟩, hadm⟩ := h
            have hpre' := hpre
            simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks,
              Bool.and_eq_true] at hpre'
            refine ⟨key, sys, expected, msgs, pb, rfl, hs, hf, rfl, rfl, rfl,
              ⟨Admissible.batchCoveredOk_sound hpre'.1.1,
                Admissible.rowBudgetOk_sound hpre'.2⟩, ?_, hcl, hml, hadm⟩
            simp only [Profile.pinnedBatchCheckOfWith, hpre, hv, Bool.and_self]
      · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true

/-- **What acceptance by `verifyBytesPinnedOf P G` means**: the inputs decode, the key carries
the pinning flag and describes a system with the profile's FRI parameters, the batch is within
the profile's size bounds and row budgets, the byte-level check of the profile accepts it
against `G`, and it carries the expected claims and messages. -/
theorem Profile.verifyBytesPinnedOf_accepts {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.zk = false ∧ P.stage1Pinning = true ∧ ∃ key sys expected msgs pb,
      decodeKey vkBytes = some key ∧ key.toPinnedSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs
        ∧ decodeBatchPinned proofBytes = some pb
        ∧ Exec.Stark.BatchCoveredPinned sys P.bounds.toBounds pb
        ∧ P.pinnedBatchCheckOf key sys G pb = true
        ∧ batchClaims pb.batch = expected ∧ pb.batch.preamble.messages = msgs
        ∧ P.statementAdmitted sys expected msgs = true :=
  Profile.verifyBytesPinnedOf_acceptsWith (qlog := Stark.quotientLog) (h := h) ..

end Cryptix.CertiFRI.Stark

namespace Cryptix.CertiFRI.P3.ByteLinkPinned

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Encoding ByteOracle ByteLink GoldilocksExt3

/-- The batch a pinned proof decodes to, or the empty pinned batch. -/
def pinnedBatchOf (proofBytes : ByteArray) : PinnedBatch :=
  (decodeBatchPinned proofBytes).getD ⟨⟨⟨#[], #[]⟩, #[]⟩, #[]⟩

/-- `ByteLinkObligationPinned`, with the shape check `shapeOkWith qlog`. -/
def ByteLinkObligationPinnedWith (qlog : Circuit Goldilocks → ℕ)
    (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots width N : ℕ) (Q' : ℕ → ℕ) (ε : ℕ → ℝ) (θ : ℝ) : Prop :=
  ∃ verifyM : PinnedBatch → OracleComp ByteAns Bool,
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb) N verifyM ∧
    ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
      ∀ attempt : A → PinnedBatch,
        ∃ adv' : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
            width) A,
          adv'.QueryBound (Q' Q) ∧
          prob (fun out _ => out.2 = true ∧
              ∀ (l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width))
                (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width x),
                BatchViolatesPinnedJ s₀ starkModel sys θ l f (attempt out.1))
              (byteExperiment verifyM adv attempt) [] ≤
            prob (fun out l =>
                (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                    width x,
                  (∀ x y, l.dlookup x = some y → f x = y) ∧
                    batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys P.multiArity f
                      (attempt out.1) = true) ∧
                  BatchCoveredPinned sys P.bounds.toBounds (attempt out.1) ∧
                  ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots
                      slots width))
                    (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                      width x),
                    BatchViolatesPinnedJ s₀ starkModel sys θ l' f (attempt out.1))
              (batchExperimentPinnedSponge s₀ starkModel sys P.bounds.toBounds P.multiArity adv'
                attempt) [] + ε Q

/-- **The remaining obligation: the link between the pinned byte-level verifier and the ideal
pinned verifier.**

For the profile `P`, the key `key` and its pinned system `sys`: there is a computation
`verifyM` of the profile's byte-level check (`Profile.pinnedBatchCheckOf`) with at most `N`
oracle queries, and for every byte-level adversary with at most `Q` queries and every map
`attempt` from its outputs to pinned batches there is a field-level adversary with at most
`Q' Q` queries such that the byte-level experiment accepts an attempt that is bad for every
ideal log and oracle (`BatchViolatesPinnedJ` at `θ`) with at most the probability that the
ideal pinned experiment accepts one within the bounds (`BatchCoveredPinned`), plus `ε Q`.

The event is fixed to the bad event of the soundness theorem; the obligation is not claimed for
every property of attempts. -/
def ByteLinkObligationPinned (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots width N : ℕ) (Q' : ℕ → ℕ) (ε : ℕ → ℝ) (θ : ℝ) : Prop :=
  ∃ verifyM : PinnedBatch → OracleComp ByteAns Bool,
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
    ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
      ∀ attempt : A → PinnedBatch,
        ∃ adv' : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
            width) A,
          adv'.QueryBound (Q' Q) ∧
          prob (fun out _ => out.2 = true ∧
              ∀ (l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width))
                (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width x),
                BatchViolatesPinnedJ s₀ starkModel sys θ l f (attempt out.1))
              (byteExperiment verifyM adv attempt) [] ≤
            prob (fun out l =>
                (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                    width x,
                  (∀ x y, l.dlookup x = some y → f x = y) ∧
                    batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f
                      (attempt out.1) = true) ∧
                  BatchCoveredPinned sys P.bounds.toBounds (attempt out.1) ∧
                  ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots
                      slots width))
                    (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                      width x),
                    BatchViolatesPinnedJ s₀ starkModel sys θ l' f (attempt out.1))
              (batchExperimentPinnedSponge s₀ starkModel sys P.bounds.toBounds P.multiArity adv'
                attempt) [] + ε Q

/-- `verifyBytesPinned_soundness_v6_569`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569With {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toPinnedSystem = some sys) (hma : P.multiArity = false)
    (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries) (hqpow : P.fri.queryPowBits = 20)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {s₀ : Digest} {fslots slots width N : ℕ} {Q' : ℕ → ℕ} {ε : ℕ → ℝ}
    (hfslots : 32 ≤ fslots) (hslots : P.fri.numQueries + 1 ≤ slots)
    (hcommit : P.fri.commitPowBits ≤ width) (hquery : P.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (hε : ∀ Q, 0 ≤ ε Q)
    (hlink : ByteLinkObligationPinnedWith qlog P key sys s₀ fslots slots width N Q' ε (569 / 1024)) :
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        6 * (Q' Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
          2 ^ 128 →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width))
                (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width x),
                BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l' f
                  (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2.2) [] ≤
            ((Q' Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) / 2 ^ 128 + ε Q := by
  obtain ⟨verifyM, hv, hred⟩ := hlink
  refine ⟨verifyM, hv, fun A adv Q hadv hQ output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, -, key', sys', -, -, -, hk', hs', hf', -⟩ :=
        Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
      rw [hk] at hk'
      cases hk'
      rw [hs] at hs'
      cases hs'
      exact hf hf'
    · rw [prob_false]
      exact add_nonneg (by positivity) (hε Q)
  obtain ⟨adv', hq', hle⟩ := hred A adv Q hadv fun a => pinnedBatchOf (output a).2.2
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hle.trans (add_le_add ?_ le_rfl))
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
    rw [hk] at hk'
    cases hk'
    rw [hs] at hs'
    cases hs'
    have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv adv _ hout G hG, hbo]
    exact hchk
  · have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
    have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
    have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
    have hideal := soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checkedWith (qlog := qlog) P.bounds s₀ sys
      hbl' hqn' hqpow' hadm hpinOk hmainOk hfslots (hf ▸ hslots) (hf ▸ hcommit) (hf ▸ hquery)
      hwidth hq' hQ (fun a => pinnedBatchOf (output a).2.2)
    rw [hma]
    refine (prob_mono (fun out l hE => ?_) _ _).trans hideal
    obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
    exact ⟨f, hfl, hma ▸ hacc, hcov, hbad l f⟩

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for binary profiles at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)`, from the link.**

For a key that decodes to a pinned system `sys` with the checks of an admissible key
(`System.admissible`, `Admissible.pinningOk` at `L = 5` for the profile's bounds,
`Admissible.mainWidthOk`), a binary profile with those FRI parameters, and the obligation
`ByteLinkObligationPinned` at `θ = 569 / 1024`: an adversary in the byte-level experiment with
at most `Q` queries outputs claims, messages and a proof that
`Profile.verifyBytesPinnedOf P G` accepts, for an oracle `G` that agrees with the final log,
while the decoded batch is bad for every ideal log and oracle (no choice of one Johnson-ball
tuple per (shard, active circuit) satisfying every constraint, taking the absorbed values at
`z₀`, has balanced lookup messages over the batch), with probability at most
`N' / 2 ^ 128 + ε Q`, `N' = Q' Q + S_max · shardQueriesPinnedSponge`.

The FRI parameters are required of the profile only: the verifier rejects every key whose FRI
parameters differ from the profile's (`sys.fri ≠ P.fri`), so for such a key the event is empty. -/
theorem verifyBytesPinned_soundness_v6_569 {P : Profile} {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toPinnedSystem = some sys) (hma : P.multiArity = false)
    (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries) (hqpow : P.fri.queryPowBits = 20)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {s₀ : Digest} {fslots slots width N : ℕ} {Q' : ℕ → ℕ} {ε : ℕ → ℝ}
    (hfslots : 32 ≤ fslots) (hslots : P.fri.numQueries + 1 ≤ slots)
    (hcommit : P.fri.commitPowBits ≤ width) (hquery : P.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) (hε : ∀ Q, 0 ≤ ε Q)
    (hlink : ByteLinkObligationPinned P key sys s₀ fslots slots width N Q' ε (569 / 1024)) :
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        6 * (Q' Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
          2 ^ 128 →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width))
                (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width x),
                BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l' f
                  (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2.2) [] ≤
            ((Q' Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) :
              ℝ) / 2 ^ 128 + ε Q :=
  verifyBytesPinned_soundness_v6_569With (qlog := Stark.quotientLog) (hk := hk) (hs := hs)
    (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hadm := hadm) (hpinOk := hpinOk)
    (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit)
    (hquery := hquery) (hwidth := hwidth) (hε := hε) (hlink := hlink) ..

/-! ## The link from a transcript simulator -/

open ByteLinkHybrid

/-- **The query count of the pinned byte-level check**: a computation of
`Profile.pinnedBatchCheckOf` with at most `N` queries against every oracle. -/
def PinnedQueryCount (P : Profile) (key : Key) (sys : System Goldilocks Digest) (N : ℕ) : Prop :=
  ∃ verifyM : PinnedBatch → OracleComp ByteAns Bool,
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM

/-- `PinnedTranscriptSimulation`, with the shape check `shapeOkWith qlog`. -/
def PinnedTranscriptSimulationWith (qlog : Circuit Goldilocks → ℕ)
    (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots width N c : ℕ) : Prop :=
  ∃ (verifyM : PinnedBatch → OracleComp ByteAns Bool) (Accepts : Log ByteAns → PinnedBatch → Prop)
    (z₀ : Digest),
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb) N verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    Nonempty (IdealSimulator fslots slots width s₀ z₀
      (fun f pb => batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys P.multiArity f pb) Accepts c)

/-- **The transcript simulator of the pinned byte-level check**: a computation of
`Profile.pinnedBatchCheckOf` with at most `N` queries, a predicate on logs that its accepting
runs from a log without new queries satisfy, and an `IdealSimulator` (`P3/ByteLinkHybrid.lean`)
for that predicate and the ideal pinned verifier `batchPinnedPrunedSpongeAccepts`, with
byte-level bad event `HybridBad z₀` for some digest `z₀`, field-level bad event `SpongeBad s₀`
and at most `c` coordinate queries per byte-level query. -/
def PinnedTranscriptSimulation (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots width N c : ℕ) : Prop :=
  ∃ (verifyM : PinnedBatch → OracleComp ByteAns Bool) (Accepts : Log ByteAns → PinnedBatch → Prop)
    (z₀ : Digest),
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    Nonempty (IdealSimulator fslots slots width s₀ z₀
      (fun f pb => batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb) Accepts c)

/-- `batchCoveredPinned_of_pinnedBatchCheckOf`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem batchCoveredPinned_of_pinnedBatchCheckOfWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {G : DomainSep.KeyedInput → Digest} {pb : PinnedBatch}
    (h : P.pinnedBatchCheckOfWith qlog key sys G pb = true) : BatchCoveredPinned sys P.bounds.toBounds pb := by
  simp only [Profile.pinnedBatchCheckOfWith, Profile.pinnedPreambleChecks, Profile.preambleChecks,
    Bool.and_eq_true] at h
  exact ⟨Admissible.batchCoveredOk_sound h.1.1.1, Admissible.rowBudgetOk_sound h.1.2⟩

/-- Acceptance by the pinned byte-level check gives the coverage bounds. -/
theorem batchCoveredPinned_of_pinnedBatchCheckOf {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {G : DomainSep.KeyedInput → Digest} {pb : PinnedBatch}
    (h : P.pinnedBatchCheckOf key sys G pb = true) : BatchCoveredPinned sys P.bounds.toBounds pb :=
  batchCoveredPinned_of_pinnedBatchCheckOfWith (qlog := Stark.quotientLog) (h := h) ..

/-- **The query count of the pinned byte-level check is proved**: at most
`pinnedBatchQueries q S = 2304 + S · (50721 + 6985 q)` queries, for `q` the number of queries of
FRI of the system and `S` the profile's bound on the number of shards. A batch beyond the size
bounds is rejected by the preamble checks before anything is hashed. -/
theorem pinnedQueryCount (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    PinnedQueryCount P key sys (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) :=
  exists_computes fun pb => by
    by_cases h : P.pinnedPreambleChecks sys pb.batch = true
    · have hpre := h
      simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true] at hpre
      have hS : pb.batch.preamble.headers.size ≤ P.bounds.shards :=
        (Admissible.batchCoveredOk_sound hpre.1.1).shards
      refine (((ByteQueries.qc_verifyBatchPinned .v6Batch P.multiArity (v6BatchInit key) sys
        pb).map fun v => P.pinnedPreambleChecks sys pb.batch && v).congr fun G => rfl).mono ?_
      unfold ByteQueries.pinnedBatchQueries
      gcongr
    · refine ((ByteQueries.QueryComputable.const false).congr fun G => ?_).mono (Nat.zero_le _)
      simp [Profile.pinnedBatchCheckOf, h]

/-- `byteLinkObligationPinned_of_simulation`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem byteLinkObligationPinned_of_simulationWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {s₀ : Digest} {fslots slots width N c : ℕ} {θ : ℝ}
    (hS : PinnedTranscriptSimulationWith qlog P key sys s₀ fslots slots width N c) :
    ByteLinkObligationPinnedWith qlog P key sys s₀ fslots slots width N (hybridQueries c N)
      (hybridLoss c N) θ := by
  obtain ⟨verifyM, _, _, hv, hfaith, ⟨S⟩⟩ := hS
  refine ⟨verifyM, hv, fun A adv Q hadv attempt =>
    ⟨S.adversary verifyM adv attempt, S.queryBound_adversary hv.queryBound hadv attempt, ?_⟩⟩
  exact prob_byteExperiment_le_hybridLoss S hv hfaith adv hadv attempt _
    (fun a => BatchCoveredPinned sys P.bounds.toBounds a ∧ ∀ l f,
      BatchViolatesPinnedJ s₀ starkModel sys θ l f a)
    (fun _ _ hacc hbad => ⟨(batchCoveredPinned_of_pinnedBatchCheckOfWith (qlog := qlog)) hacc, hbad⟩) _
    fun _ _ _ _ h => outcome_bind_pure_fst h

/-- **`ByteLinkObligationPinned` from a query count and a transcript simulator**, with
`Q' Q = c · (Q + N)` (`hybridQueries c N`) and
`ε Q = ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, `M = c · (Q + N)`
(`hybridLoss c N`). -/
theorem byteLinkObligationPinned_of_simulation {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {s₀ : Digest} {fslots slots width N c : ℕ} {θ : ℝ}
    (hS : PinnedTranscriptSimulation P key sys s₀ fslots slots width N c) :
    ByteLinkObligationPinned P key sys s₀ fslots slots width N (hybridQueries c N)
      (hybridLoss c N) θ :=
  byteLinkObligationPinned_of_simulationWith (qlog := Stark.quotientLog) (hS := hS) ..

/-- `verifyBytesPinned_soundness_v6_569_of_simulation`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569_of_simulationWith {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toPinnedSystem = some sys) (hma : P.multiArity = false)
    (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries) (hqpow : P.fri.queryPowBits = 20)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {s₀ : Digest} {fslots slots width c : ℕ}
    (hfslots : 32 ≤ fslots) (hslots : P.fri.numQueries + 1 ≤ slots)
    (hcommit : P.fri.commitPowBits ≤ width) (hquery : P.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hsim : PinnedTranscriptSimulationWith qlog P key sys s₀ fslots slots width
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) c) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        6 * (c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
          2 ^ 128 →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width))
                (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width x),
                BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l' f
                  (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2.2) [] ≤
            ((c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
              ℕ) : ℝ) / 2 ^ 128 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) :=
  verifyBytesPinned_soundness_v6_569With (qlog := qlog) hk hs hma hbl hqn hqpow hadm hpinOk hmainOk hfslots hslots
    hcommit hquery hwidth (hybridLoss_nonneg c _)
    (byteLinkObligationPinned_of_simulationWith (qlog := qlog) hsim)

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for binary profiles at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)`, from a transcript simulator.**

`verifyBytesPinned_soundness_v6_569` with the link `ByteLinkObligationPinned` replaced by the one
statement it is proved from besides proved facts (`byteLinkObligationPinned_of_simulation`,
`pinnedQueryCount`): a transcript simulator with at most `c` field-level queries per byte-level
query (`PinnedTranscriptSimulation`). With `N = pinnedBatchQueries q S_max`
(`= 2304 + S_max · (50721 + 6985 q)`, `q` the number of queries of FRI) and `M = c · (Q + N)`,
the byte-level experiment accepts claims and a proof whose decoded batch is bad for every ideal
log and oracle with probability at most
`(M + S_max · shardQueriesPinnedSponge) / 2 ^ 128 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`. -/
theorem verifyBytesPinned_soundness_v6_569_of_simulation {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toPinnedSystem = some sys) (hma : P.multiArity = false)
    (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries) (hqpow : P.fri.queryPowBits = 20)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {s₀ : Digest} {fslots slots width c : ℕ}
    (hfslots : 32 ≤ fslots) (hslots : P.fri.numQueries + 1 ≤ slots)
    (hcommit : P.fri.commitPowBits ≤ width) (hquery : P.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hsim : PinnedTranscriptSimulation P key sys s₀ fslots slots width
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) c) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        6 * (c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
          2 ^ 128 →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width))
                (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                  width x),
                BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l' f
                  (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2.2) [] ≤
            ((c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
              ℕ) : ℝ) / 2 ^ 128 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) :=
  verifyBytesPinned_soundness_v6_569_of_simulationWith (qlog := Stark.quotientLog) (hk := hk)
    (hs := hs) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots)
    (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hsim := hsim) ..

end Cryptix.CertiFRI.P3.ByteLinkPinned
