import CryptixProofs.CertiFRI.P3.VerifyBytesWeak
import CryptixProofs.CertiFRI.P3.KeyChecksCompactSingle
import Cryptix.CertiFRI.P3.CompactWeak

/-!
# Soundness of the compact single-proof verifier without the quotient-domain bound

`Profile.verifyCompactSingleBytesWeak` (`Cryptix/CertiFRI/P3/CompactWeak.lean`) is
`Profile.verifyCompactSingleBytes` with the shape check `shapeOkWeak`: for an active circuit with a
trace of `2 ^ k` rows it checks `k ≤ maxLogDegree` in place of
`k + log₂ quotientDegree ≤ maxLogDegree`. Every lemma of the single-proof soundness chain that reads
the shape check is proved for `shapeOkWith qlog`, for every `qlog` (the theorems named `…With`);
the shipped theorems are their instances at `quotientLog`, and this file states their instances at
`fun _ => 0`, the weak verifier, with the same bounds and conclusions.

## Main results

* `Profile.verifyCompactSingleBytesWeakOf_keyedDigest`: against the keyed BLAKE3 digest, the oracle
  form of the weak verifier is `Profile.verifyCompactSingleBytesWeak`.
* `Profile.verifyCompactSingleBytesWeak_of_verifyCompactSingleBytes`,
  `Profile.verifyCompactSingleBytesWeakOf_of_verifyCompactSingleBytesOf`: every input the shipped
  verifier accepts, the weak verifier accepts.
* `verifyCompactSingleBytesWeak_soundness_<preset>[_noFixed]_checked_plain_field_base[_tight]` at
  the presets `ep1Balanced`, `ep1UltraZk`, `ep1Fast`: the soundness theorems over the key
  checkers, with balance in the field, for the weak verifier.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.Exec.Stark Encoding

/-- The compact single-proof verifier without the quotient-domain bound, with keyed BLAKE3
answered by the oracle `G`. -/
abbrev Profile.verifyCompactSingleBytesWeakOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  P.verifyCompactSingleBytesOfWith (fun _ => 0) G vkBytes claimsBytes compactBytes

/-- The check of a decoded single proof without the quotient-domain bound, against the oracle
`G`. -/
abbrev Profile.singleCheckWeakOf (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ShardProof) :
    Bool :=
  P.singleCheckOfWith (fun _ => 0) G key sys claims p

/-- `Profile.verifySingleOf_keyedDigest`, for the shape check with any quotient-domain bound
`qlog`. -/
theorem Profile.verifySingleOf_keyedDigestWith (qlog : Circuit Goldilocks → ℕ) (P : Profile)
    (init : ChallengerState) (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (p : ShardProof) :
    P.verifySingleOfWith qlog keyedDigest init sys claims p =
      P.verifySingleWith qlog init sys claims p := by
  unfold Profile.verifySingleOfWith Profile.verifySingleWith v6InputMmcs v6FriMmcs
    challenger3V6Single
  rw [baseHasherOf_keyedDigest, ext3HasherOf_keyedDigest, challengerOf_keyedDigest]
  rfl

/-- `Profile.verifyCompactSingleBytesOf_keyedDigest`, for the shape check with any quotient-domain
bound `qlog`. -/
theorem Profile.verifyCompactSingleBytesOf_keyedDigestWith (qlog : Circuit Goldilocks → ℕ)
    (P : Profile) (vkBytes claimsBytes compactBytes : ByteArray) :
    P.verifyCompactSingleBytesOfWith qlog keyedDigest vkBytes claimsBytes compactBytes =
      P.verifyCompactSingleBytesWith qlog vkBytes claimsBytes compactBytes := by
  have hc : P.singleCheckOfWith qlog keyedDigest = P.singleCheckWith qlog := by
    funext key sys claims p
    unfold Profile.singleCheckOfWith Profile.singleCheckWith
    rw [Profile.verifySingleOf_keyedDigestWith]
  unfold Profile.verifyCompactSingleBytesOfWith Profile.verifyCompactSingleBytesWith
  rw [hc]
  rfl

/-- **At the keyed BLAKE3 digest, the oracle form of the weak compact verifier is
`Profile.verifyCompactSingleBytesWeak`.** -/
theorem Profile.verifyCompactSingleBytesWeakOf_keyedDigest (P : Profile)
    (vkBytes claimsBytes compactBytes : ByteArray) :
    P.verifyCompactSingleBytesWeakOf keyedDigest vkBytes claimsBytes compactBytes =
      P.verifyCompactSingleBytesWeak vkBytes claimsBytes compactBytes :=
  Profile.verifyCompactSingleBytesOf_keyedDigestWith _ P vkBytes claimsBytes compactBytes

/-- A smaller quotient-domain bound accepts more single proofs, for the single-proof verifier of a
profile against any oracle. -/
theorem Profile.verifySingleOfWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {init : ChallengerState} {sys : System Goldilocks Digest} {claims : Array (Array Goldilocks)}
    {p : ShardProof} (h : P.verifySingleOfWith qlog G init sys claims p = true) :
    P.verifySingleOfWith qlog' G init sys claims p = true := by
  unfold Profile.verifySingleOfWith at h ⊢
  cases hm : P.multiArity <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact verifyTensorWith_mono hq h
  · exact verifyTensorMultiArityWith_mono hq h

/-- A smaller quotient-domain bound accepts more single proofs, for the single-proof verifier of a
profile. -/
theorem Profile.verifySingleWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile} {init : ChallengerState}
    {sys : System Goldilocks Digest} {claims : Array (Array Goldilocks)} {p : ShardProof}
    (h : P.verifySingleWith qlog init sys claims p = true) :
    P.verifySingleWith qlog' init sys claims p = true := by
  unfold Profile.verifySingleWith at h ⊢
  cases hm : P.multiArity <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact verifyTensorWith_mono hq h
  · exact verifyTensorMultiArityWith_mono hq h

/-- A smaller quotient-domain bound accepts more inputs, for the compact single-proof verifier of
a profile against any oracle. -/
theorem Profile.verifyCompactSingleBytesOfWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactSingleBytesOfWith qlog G vkBytes claimsBytes compactBytes = true) :
    P.verifyCompactSingleBytesOfWith qlog' G vkBytes claimsBytes compactBytes = true := by
  unfold Profile.verifyCompactSingleBytesOfWith at h ⊢
  revert h
  cases (P.zk || P.stage1Pinning) <;> simp only [Bool.false_eq_true, ↓reduceIte, imp_self]
  cases decodeKey vkBytes <;> simp only [imp_self]
  rename_i key
  cases key.toSystem <;> simp only [imp_self]
  rename_i sys
  by_cases hf : sys.fri ≠ P.fri
  · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, imp_self]
  simp only [hf, ↓reduceIte]
  cases decodeClaims claimsBytes <;> cases decodeCompactV6 key.compactShape compactBytes <;>
    try simp only [imp_self]
  simp only [Profile.singleCheckOfWith, Bool.and_eq_true]
  exact fun h => ⟨⟨h.1.1, Profile.verifySingleOfWith_mono hq h.1.2⟩, h.2⟩

/-- A smaller quotient-domain bound accepts more inputs, for the compact single-proof verifier of
a profile. -/
theorem Profile.verifyCompactSingleBytesWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile} {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactSingleBytesWith qlog vkBytes claimsBytes compactBytes = true) :
    P.verifyCompactSingleBytesWith qlog' vkBytes claimsBytes compactBytes = true := by
  unfold Profile.verifyCompactSingleBytesWith at h ⊢
  revert h
  cases (P.zk || P.stage1Pinning) <;> simp only [Bool.false_eq_true, ↓reduceIte, imp_self]
  cases decodeKey vkBytes <;> simp only [imp_self]
  rename_i key
  cases key.toSystem <;> simp only [imp_self]
  rename_i sys
  by_cases hf : sys.fri ≠ P.fri
  · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, imp_self]
  simp only [hf, ↓reduceIte]
  cases decodeClaims claimsBytes <;> cases decodeCompactV6 key.compactShape compactBytes <;>
    try simp only [imp_self]
  simp only [Profile.singleCheckWith, Bool.and_eq_true]
  exact fun h => ⟨⟨h.1.1, Profile.verifySingleWith_mono hq h.1.2⟩, h.2⟩

/-- **Every input the shipped compact single-proof verifier accepts, the weak verifier
accepts.** -/
theorem Profile.verifyCompactSingleBytesWeak_of_verifyCompactSingleBytes {P : Profile}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true) :
    P.verifyCompactSingleBytesWeak vkBytes claimsBytes compactBytes = true :=
  Profile.verifyCompactSingleBytesWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

/-- **Against every oracle, every input the shipped compact single-proof verifier accepts, the
weak verifier accepts.** -/
theorem Profile.verifyCompactSingleBytesWeakOf_of_verifyCompactSingleBytesOf {P : Profile}
    {G : DomainSep.KeyedInput → Digest} {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes = true) :
    P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes = true :=
  Profile.verifyCompactSingleBytesOfWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

end Cryptix.CertiFRI.Stark


namespace Cryptix.CertiFRI.P3.KeyChecked

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle
  TightBound

/-- One-shard soundness for the balanced EP1 preset with imported keys without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1Balanced_checked_plain_field_base {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) :=
  verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_baseWith (qlog := fun _ => 0)
    hchk

/-- One-shard soundness for the balanced EP1 preset with keys without fixed traces without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1Balanced_noFixed_checked_plain_field_base
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balanced k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) :=
  verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_baseWith (qlog := fun _ => 0)
    hdec hchk

/-- Tight one-shard soundness for the balanced EP1 preset with imported keys without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1Balanced_checked_plain_field_base_tight {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) :=
  verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tightWith (qlog := fun _ => 0)
    hchk

/-- Tight one-shard soundness for the balanced EP1 preset with keys without fixed traces without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1Balanced_noFixed_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balanced k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) :=
  verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tightWith (qlog := fun _ => 0)
    hdec hchk

/-- One-shard soundness for the ultra-compact EP1 preset with imported keys without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1UltraZk_checked_plain_field_base {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) :=
  verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_baseWith (qlog := fun _ => 0)
    hchk

/-- One-shard soundness for the ultra-compact EP1 preset with keys without fixed traces without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1UltraZk_noFixed_checked_plain_field_base
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZk k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) :=
  verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_baseWith (qlog := fun _ => 0)
    hdec hchk

/-- Tight one-shard soundness for the ultra-compact EP1 preset with imported keys without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1UltraZk_checked_plain_field_base_tight {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) :=
  verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tightWith (qlog := fun _ => 0)
    hchk

/-- Tight one-shard soundness for the ultra-compact EP1 preset with keys without fixed traces without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZk k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) :=
  verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tightWith (qlog := fun _ => 0)
    hdec hchk

/-- One-shard soundness for the fast EP1 preset with imported keys without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1Fast_checked_plain_field_base {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) :=
  verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_baseWith (qlog := fun _ => 0) hchk

/-- One-shard soundness for the fast EP1 preset with keys without fixed traces without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1Fast_noFixed_checked_plain_field_base
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fast k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) :=
  verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_baseWith (qlog := fun _ => 0)
    hdec hchk

/-- Tight one-shard soundness for the fast EP1 preset with imported keys without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1Fast_checked_plain_field_base_tight {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesWeakOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) :=
  verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tightWith (qlog := fun _ => 0)
    hchk

/-- Tight one-shard soundness for the fast EP1 preset with keys without fixed traces without the quotient-domain bound. -/
theorem verifyCompactSingleBytesWeak_soundness_ep1Fast_noFixed_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fast k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesWeakOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) :=
  verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tightWith (qlog := fun _ => 0)
    hdec hchk

end Cryptix.CertiFRI.P3.KeyChecked
