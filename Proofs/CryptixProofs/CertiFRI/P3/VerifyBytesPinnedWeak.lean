import CryptixProofs.CertiFRI.Exec.Stark.PinnedWeak
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedSound
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedChecked
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixedField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedTight
import CryptixProofs.CertiFRI.P3.KeyChecksImported

/-!
# Soundness of the pinned byte-level verifier without the quotient-domain bound

`Profile.verifyBytesPinnedWeak` (`Cryptix/CertiFRI/P3/VerifyBytesPinnedWeak.lean`) is
`Profile.verifyBytesPinned` with the shape check `shapeOkWeak`: for an active circuit with a trace
of `2 ^ k` rows it checks `k ≤ maxLogDegree` in place of `k + log₂ quotientDegree ≤ maxLogDegree`.
The quotient-domain bound is what the honest prover needs to compute the quotient; the verifier
only reads the quotient's chunks at `ζ`, and no soundness argument reads the bound. Every lemma of
the pinned soundness chain that reads the shape check is proved for `shapeOkWith qlog`, for every
`qlog` (the theorems named `…With`); the shipped theorems are their instances at `quotientLog`, and
this file states their instances at `fun _ => 0`, the weak verifier, with the same bounds and
conclusions.

## Main results

* `Profile.verifyBytesPinnedWeakOf_keyedDigest`: against the keyed BLAKE3 digest, the oracle form
  of the weak verifier is `Profile.verifyBytesPinnedWeak`.
* `Profile.verifyBytesPinnedWeak_of_verifyBytesPinned`: every input the shipped verifier accepts,
  the weak verifier accepts.
* `verifyBytesPinnedWeak_soundness_v6_569_final`, `…_keyed_checked`, `…_keyed_plain_field`,
  `…_keyed_plain_field_base_tight`, `…_noFixed`, `…_noFixed_plain_field`,
  `…_noFixed_plain_field_base_tight`, `…_imported_plain_field_base_tight_checked`: the soundness
  theorems of the pinned byte-level verifier for the weak verifier.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.Exec.Stark Encoding

/-- The pinned byte-level verifier without the quotient-domain bound, with keyed BLAKE3 answered
by the oracle `G`. -/
abbrev Profile.verifyBytesPinnedWeakOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  P.verifyBytesPinnedOfWith (fun _ => 0) G vkBytes claimsBytes messagesBytes proofBytes

/-- The byte-level check of a decoded batch without the quotient-domain bound, against the oracle
`G`. -/
abbrev Profile.pinnedBatchCheckWeakOf (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (G : DomainSep.KeyedInput → Digest) (pb : PinnedBatch) : Bool :=
  P.pinnedBatchCheckOfWith (fun _ => 0) key sys G pb

/-- **At the keyed BLAKE3 digest, the oracle form of the weak verifier is
`Profile.verifyBytesPinnedWeak`.** -/
theorem Profile.verifyBytesPinnedWeakOf_keyedDigest (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesPinnedWeakOf keyedDigest vkBytes claimsBytes messagesBytes proofBytes =
      P.verifyBytesPinnedWeak vkBytes claimsBytes messagesBytes proofBytes :=
  Profile.verifyBytesPinnedOf_keyedDigestWith P vkBytes claimsBytes messagesBytes proofBytes

/-- A smaller quotient-domain bound accepts more batches, for the STARK verifier of a profile. -/
theorem Profile.verifyBatchPinnedWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile} {init : ChallengerState}
    {sys : System Goldilocks Digest} {pb : PinnedBatch}
    (h : P.verifyBatchPinnedWith qlog init sys pb = true) :
    P.verifyBatchPinnedWith qlog' init sys pb = true := by
  unfold Profile.verifyBatchPinnedWith at h ⊢
  cases hm : P.multiArity <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    exact Cryptix.CertiFRI.Exec.Stark.verifyBatchPinnedWith_mono hq h

/-- A smaller quotient-domain bound accepts more inputs, for the pinned byte-level verifier of a
profile. -/
theorem Profile.verifyBytesPinnedWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesPinnedWith qlog vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.verifyBytesPinnedWith qlog' vkBytes claimsBytes messagesBytes proofBytes = true := by
  unfold Profile.verifyBytesPinnedWith at h ⊢
  revert h
  cases (P.zk || !P.stage1Pinning) <;> simp only [Bool.false_eq_true, ↓reduceIte, imp_self]
  cases decodeKey vkBytes <;> simp only [imp_self]
  rename_i key
  cases key.toPinnedSystem <;> simp only [imp_self]
  rename_i sys
  by_cases hf : sys.fri ≠ P.fri
  · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, imp_self]
  simp only [hf, ↓reduceIte]
  cases decodeClaims claimsBytes <;> cases decodeMessages messagesBytes <;>
    cases decodeBatchPinned proofBytes <;> try simp only [imp_self]
  simp only [Bool.and_eq_true]
  exact fun h => ⟨⟨⟨h.1.1.1, Profile.verifyBatchPinnedWith_mono hq h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- **Every input the shipped pinned byte-level verifier accepts, the weak verifier accepts.** -/
theorem Profile.verifyBytesPinnedWeak_of_verifyBytesPinned {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.verifyBytesPinnedWeak vkBytes claimsBytes messagesBytes proofBytes = true :=
  Profile.verifyBytesPinnedWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

end Cryptix.CertiFRI.Stark

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire
  GoldilocksExt3
open VerifyBytesPinnedSound VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed VerifyBytesPinnedImported
  KeyChecked TranscriptSim TightBound

/-- The byte-level check of an attempt for a key generated from `T`, without the quotient-domain
bound. -/
noncomputable abbrev fixedCheckWeakOf (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (G : DomainSep.KeyedInput → Digest) (a : Digest × PinnedBatch) :
    Bool :=
  fixedCheckOfWith (fun _ => 0) P k₀ sys T G a

/-- **`verifyBytesPinned_soundness_v6_569_final` without the quotient-domain bound**: the statement
of `verifyBytesPinned_soundness_v6_569_final`, with the same bound, for the pinned byte-level
verifier with `shapeOkWeak` in place of `shapeOk` in every shard (`Profile.verifyBytesPinnedWeak`).
-/
theorem verifyBytesPinnedWeak_soundness_v6_569_final {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toPinnedSystem = some sys) (hma : P.multiArity = false)
    (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries) (hqpow : P.fri.queryPowBits = 20)
    (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let slots := max P.fri.numQueries sys.fri.numQueries + 1
    ∃ verifyM, ComputesByteVerifier
    (fun G pb => P.pinnedBatchCheckWeakOf key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        6 * (c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
          2 ^ 128 →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32 slots 64))
                (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32 slots 64 x),
                BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l' f
                  (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2.2) [] ≤
            ((c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
              ℕ) : ℝ) / 2 ^ 128 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) :=
  verifyBytesPinned_soundness_v6_569_finalWith (qlog := fun _ => 0) (hk := hk) (hs := hs)
    (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (s₀ := s₀)

/-- **`verifyBytesPinned_soundness_v6_569_keyed_checked` without the quotient-domain bound**: the
statement of `verifyBytesPinned_soundness_v6_569_keyed_checked`, with the same bound, for the pinned
byte-level verifier with `shapeOkWeak` in place of `shapeOk` in every shard
(`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedWeak_soundness_v6_569_keyed_checked
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHolds starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_soundness_v6_569_keyed_checkedWith (qlog := fun _ => 0) (hw := hw) (hck := hck)
    (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hcpow := hcpow)
    (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk) (hkey := hkey) (hstmt := hstmt)
    (s₀ := s₀)

/-- **`verifyBytesPinned_soundness_v6_569_keyed_plain_field` without the quotient-domain bound**:
the statement of `verifyBytesPinned_soundness_v6_569_keyed_plain_field`, with the same bound, for
the pinned byte-level verifier with `shapeOkWeak` in place of `shapeOk` in every shard
(`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field
    {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlain starkModel sys T P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_soundness_v6_569_keyed_plain_fieldWith (qlog := fun _ => 0) (hw := hw)
    (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow)
    (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk) (hplainC := hplainC)
    (s₀ := s₀)

/-- **`verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight` without the quotient-domain
bound**: the statement of `verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight`, with
the same bound, for the pinned byte-level verifier with `shapeOkWeak` in place of `shapeOk` in every
shard (`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field_base_tight
    {P : Profile}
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W :=
  verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tightWith (qlog := fun _ => 0)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀)

/-- **`verifyBytesPinned_soundness_v6_569_noFixed` without the quotient-domain bound**: the
statement of `verifyBytesPinned_soundness_v6_569_noFixed`, with the same bound, for the pinned
byte-level verifier with `shapeOkWeak` in place of `shapeOk` in every shard
(`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedWeak_soundness_v6_569_noFixed
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier
    (fun G pb => P.pinnedBatchCheckWeakOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHolds starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_soundness_v6_569_noFixedWith (qlog := fun _ => 0) (hw := hw) (hck := hck)
    (hks := hks) (hnf := hnf) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow)
    (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk) (hkey := hkey)
    (hstmt := hstmt) (s₀ := s₀)

/-- **`verifyBytesPinned_soundness_v6_569_noFixed_plain_field` without the quotient-domain bound**:
the statement of `verifyBytesPinned_soundness_v6_569_noFixed_plain_field`, with the same bound, for
the pinned byte-level verifier with `shapeOkWeak` in place of `shapeOk` in every shard
(`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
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
    ∃ verifyM, ComputesByteVerifier
    (fun G pb => P.pinnedBatchCheckWeakOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesPinned_soundness_v6_569_noFixed_plain_fieldWith (qlog := fun _ => 0) (hw := hw)
    (hck := hck) (hks := hks) (hnf := hnf) (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow)
    (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk) (hplainC := hplainC)
    (s₀ := s₀)

/-- **`verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight` without the
quotient-domain bound**: the statement of
`verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight`, with the same bound, for the
pinned byte-level verifier with `shapeOkWeak` in place of `shapeOk` in every shard
(`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field_base_tight
    {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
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
    ∃ verifyM, ComputesByteVerifier
    (fun G pb => P.pinnedBatchCheckWeakOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            tightBound P.bounds.shards 0 N SQ Q W :=
  verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tightWith (qlog := fun _ => 0)
    (hw := hw) (hck := hck) (hks := hks) (hnf := hnf) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀)

/-- **`verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked` without the
quotient-domain bound**: the statement of
`verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked`, with the same bound,
for the pinned byte-level verifier with `shapeOkWeak` in place of `shapeOk` in every shard
(`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedWeak_soundness_v6_569_imported_plain_field_base_tight_checked
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksPinnedImported .binary vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toPinnedSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesPinnedWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W) :=
  verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checkedWith (qlog := fun _ => 0)
    (hchk := hchk)

/-- **`heights_of_verifyBytesPinnedOf` without the quotient-domain bound**: the statement of
`heights_of_verifyBytesPinnedOf`, with the same bound, for the pinned byte-level verifier with
`shapeOkWeak` in place of `shapeOk` in every shard (`Profile.verifyBytesPinnedWeak`). -/
theorem heights_of_verifyBytesPinnedOf_weak {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    ∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
  heights_of_verifyBytesPinnedOfWith (qlog := fun _ => 0) (hdec := hdec) (hsys := hsys)
    (hacc := hacc)

/-- **`twoAdic_of_verifyBytesPinnedOf` without the quotient-domain bound**: the statement of
`twoAdic_of_verifyBytesPinnedOf`, with the same bound, for the pinned byte-level verifier with
`shapeOkWeak` in place of `shapeOk` in every shard (`Profile.verifyBytesPinnedWeak`). -/
theorem twoAdic_of_verifyBytesPinnedOf_weak {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk) {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    ∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks) :=
  twoAdic_of_verifyBytesPinnedOfWith (qlog := fun _ => 0) (hdec := hdec) (hsys := hsys)
    (hfixed := hfixed) (hacc := hacc)

/-- **`verifyBytesPinnedOf_congr_key` without the quotient-domain bound**: the statement of
`verifyBytesPinnedOf_congr_key`, with the same bound, for the pinned byte-level verifier with
`shapeOkWeak` in place of `shapeOk` in every shard (`Profile.verifyBytesPinnedWeak`). -/
theorem verifyBytesPinnedOf_congr_key_weak {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {a b : ByteArray} (h : decodeKey a = decodeKey b)
    (claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesPinnedWeakOf G a claimsBytes messagesBytes proofBytes =
      P.verifyBytesPinnedWeakOf G b claimsBytes messagesBytes proofBytes :=
  verifyBytesPinnedOf_congr_keyWith (qlog := fun _ => 0) (h := h) (claimsBytes := claimsBytes)
    (messagesBytes := messagesBytes) (proofBytes := proofBytes)

end Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
