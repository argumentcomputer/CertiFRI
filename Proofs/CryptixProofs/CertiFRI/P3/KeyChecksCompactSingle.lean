import CryptixProofs.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleImportedField
import CryptixProofs.CertiFRI.P3.CompactSingleLb5

/-!
# The compact single-proof verifier over the key checkers, with balance in the field

The soundness theorems of `Profile.verifyCompactSingleBytes` with base-field tables and lookup
balance in the field, restated with the key checkers of `Cryptix/CertiFRI/P3/KeyChecks.lean` as their only
hypotheses on the key, the fixed traces and the profile, at each 8-ary preset, at the bound of
the keyed theorems and at the tight bound:

* `verifyCompactSingleBytes_soundness_<preset>_checked_plain_field_base[_tight]`: key bytes
  produced elsewhere with fixed traces `T`, under `Profile.keyChecksOneShardImported pre vkBytes T
  false true` (which decodes the key and recomputes its root from `T`); the statement of
  `verifyCompactSingleBytes_soundness_<preset>_imported_plain_field_base[_tight]`.
* `verifyCompactSingleBytes_soundness_<preset>_noFixed_checked_plain_field_base[_tight]`: key bytes
  decoding to a key `k` without fixed traces, under `Profile.keyChecksOneShardNoFixed pre k true`;
  the verifier reads the bytes as `k`, and the statement of
  `verifyCompactSingleBytes_soundness_<preset>_noFixed_plain_field_base[_tight]` holds.
-/

namespace Cryptix.CertiFRI.P3.KeyChecked

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle
  TightBound

/-- `verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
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
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks, (verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_baseWith (qlog := qlog))
    hdec hw hck hks hT hroot hs1 (Preset.friOk_balanced hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBBalanced` for key bytes and fixed
traces passing the key checks**: if `Profile.keyChecksOneShardImported .balanced vkBytes T false
true` returns `true`, the bytes decode to a key `k` describing a system `sys` without pinning, and
the statement of `verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_base` holds of
them. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base {P : Profile}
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
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_baseWith (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balanced k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_baseWith (qlog := qlog)) hw hck hks hnf hs1
      (Preset.friOk_balanced hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBBalanced` for key bytes without
fixed traces passing the key checks**: if `vkBytes` decodes to `k` and
`Profile.keyChecksOneShardNoFixed .balanced k true` returns `true`, then `k` describes a system
`sys` without pinning, the verifier reads `vkBytes` as the bytes of `k`, and the statement of
`verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base` holds of them. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balanced k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_baseWith (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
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
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks,
    (verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_base_tightWith (qlog := qlog))
      hdec hw hck hks hT hroot hs1 (Preset.friOk_balanced hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBBalanced` for key bytes and fixed
traces passing the key checks**: if `Profile.keyChecksOneShardImported .balanced vkBytes T false
true` returns `true`, the bytes decode to a key `k` describing a system `sys` without pinning, and
the statement of `verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_base_tight`
holds of them. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tight {P : Profile}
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
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tightWith (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balanced k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base_tightWith (qlog := qlog)) hw hck hks hnf hs1
      (Preset.friOk_balanced hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBBalanced` for key bytes without
fixed traces passing the key checks**: if `vkBytes` decodes to `k` and
`Profile.keyChecksOneShardNoFixed .balanced k true` returns `true`, then `k` describes a system
`sys` without pinning, the verifier reads `vkBytes` as the bytes of `k`, and the statement of
`verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base_tight` holds of them. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balanced k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tightWith (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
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
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks, (verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_baseWith (qlog := qlog))
    hdec hw hck hks hT hroot hs1 (Preset.friOk_ultraZk hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.ultraCompact400KBZk` for key bytes and fixed
traces passing the key checks**: if `Profile.keyChecksOneShardImported .ultraZk vkBytes T false
true` returns `true`, the bytes decode to a key `k` describing a system `sys` without pinning, and
the statement of `verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_base` holds of
them. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base {P : Profile}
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
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_baseWith (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZk k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_baseWith (qlog := qlog)) hw hck hks hnf hs1
      (Preset.friOk_ultraZk hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.ultraCompact400KBZk` for key bytes without
fixed traces passing the key checks**: if `vkBytes` decodes to `k` and
`Profile.keyChecksOneShardNoFixed .ultraZk k true` returns `true`, then `k` describes a system `sys`
without pinning, the verifier reads `vkBytes` as the bytes of `k`, and the statement of
`verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base` holds of them. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZk k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_baseWith (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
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
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks,
    (verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_base_tightWith (qlog := qlog))
      hdec hw hck hks hT hroot hs1 (Preset.friOk_ultraZk hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.ultraCompact400KBZk` for key bytes and fixed
traces passing the key checks**: if `Profile.keyChecksOneShardImported .ultraZk vkBytes T false
true` returns `true`, the bytes decode to a key `k` describing a system `sys` without pinning, and
the statement of `verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_base_tight`
holds of them. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tight {P : Profile}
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
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tightWith (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZk k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base_tightWith (qlog := qlog)) hw hck hks hnf hs1
      (Preset.friOk_ultraZk hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.ultraCompact400KBZk` for key bytes without
fixed traces passing the key checks**: if `vkBytes` decodes to `k` and
`Profile.keyChecksOneShardNoFixed .ultraZk k true` returns `true`, then `k` describes a system `sys`
without pinning, the verifier reads `vkBytes` as the bytes of `k`, and the statement of
`verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base_tight` holds of them. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZk k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tightWith (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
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
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks, (verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_baseWith (qlog := qlog))
    hdec hw hck hks hT hroot hs1 (Preset.friOk_fast hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBFast` for key bytes and fixed
traces passing the key checks**: if `Profile.keyChecksOneShardImported .fast vkBytes T false true`
returns `true`, the bytes decode to a key `k` describing a system `sys` without pinning, and the
statement of `verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_base` holds of
them. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base {P : Profile}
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
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_baseWith (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_baseWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fast k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_baseWith (qlog := qlog)) hw hck hks hnf hs1
      (Preset.friOk_fast hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBFast` for key bytes without fixed
traces passing the key checks**: if `vkBytes` decodes to `k` and `Profile.keyChecksOneShardNoFixed
.fast k true` returns `true`, then `k` describes a system `sys` without pinning, the verifier reads
`vkBytes` as the bytes of `k`, and the statement of
`verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base` holds of them. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fast k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_baseWith (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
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
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks,
    (verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_base_tightWith (qlog := qlog))
      hdec hw hck hks hT hroot hs1 (Preset.friOk_fast hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBFast` for key bytes and fixed
traces passing the key checks**: if `Profile.keyChecksOneShardImported .fast vkBytes T false true`
returns `true`, the bytes decode to a key `k` describing a system `sys` without pinning, and the
statement of `verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_base_tight` holds of
them. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tight {P : Profile}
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
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tightWith (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tight`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tightWith {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fast k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base_tightWith (qlog := qlog)) hw hck hks hnf hs1
      (Preset.friOk_fast hfri) hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBFast` for key bytes without fixed
traces passing the key checks**: if `vkBytes` decodes to `k` and `Profile.keyChecksOneShardNoFixed
.fast k true` returns `true`, then `k` describes a system `sys` without pinning, the verifier reads
`vkBytes` as the bytes of `k`, and the statement of
`verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base_tight` holds of them. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fast k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tightWith (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

/-! ## `logBlowup = 5` (blowup 32) presets -/

/-- `verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balancedLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks,
    (verifyCompactSingleBytes_soundness_lb5_imported_plain_field_baseWith (qlog := qlog))
      Lb5OneShardPreset.balancedLb5 hdec hw hck hks hT hroot hs1 (Preset.friOk_balancedLb5 hfri)
      hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBBalancedLb5` for key bytes and
fixed traces passing the key checks**. -/
theorem verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balancedLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_baseWith
    (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1BalancedLb5_noFixed_checked_plain_field_base`, for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1BalancedLb5_noFixed_checked_plain_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balancedLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_lb5_noFixed_plain_field_baseWith (qlog := qlog))
      Lb5OneShardPreset.balancedLb5 hw hck hks hnf hs1 (Preset.friOk_balancedLb5 hfri) hadm hnum
      (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBBalancedLb5` for key bytes without
fixed traces passing the key checks**. -/
theorem verifyCompactSingleBytes_soundness_ep1BalancedLb5_noFixed_checked_plain_field_base
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balancedLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1BalancedLb5_noFixed_checked_plain_field_baseWith
    (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base_tight`, for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base_tightWith
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balancedLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks,
    (verifyCompactSingleBytes_soundness_lb5_imported_plain_field_base_tightWith (qlog := qlog))
      Lb5OneShardPreset.balancedLb5 hdec hw hck hks hT hroot hs1 (Preset.friOk_balancedLb5 hfri)
      hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBBalancedLb5` for key bytes and
fixed traces passing the key checks, tight bound**. -/
theorem verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .balancedLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base_tightWith
    (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1BalancedLb5_noFixed_checked_plain_field_base_tight`, for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1BalancedLb5_noFixed_checked_plain_field_base_tightWith
    {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balancedLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_lb5_noFixed_plain_field_base_tightWith (qlog := qlog))
      Lb5OneShardPreset.balancedLb5 hw hck hks hnf hs1 (Preset.friOk_balancedLb5 hfri) hadm hnum
      (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBBalancedLb5` for key bytes without
fixed traces passing the key checks, tight bound**. -/
theorem verifyCompactSingleBytes_soundness_ep1BalancedLb5_noFixed_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .balancedLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1BalancedLb5_noFixed_checked_plain_field_base_tightWith
    (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base`, for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZkLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks,
    (verifyCompactSingleBytes_soundness_lb5_imported_plain_field_baseWith (qlog := qlog))
      Lb5OneShardPreset.ultraZkLb5 hdec hw hck hks hT hroot hs1 (Preset.friOk_ultraZkLb5 hfri)
      hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.ultraCompact400KBZkLb5` for key bytes and
fixed traces passing the key checks**. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZkLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_baseWith
    (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1UltraZkLb5_noFixed_checked_plain_field_base`, for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZkLb5_noFixed_checked_plain_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZkLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_lb5_noFixed_plain_field_baseWith (qlog := qlog))
      Lb5OneShardPreset.ultraZkLb5 hw hck hks hnf hs1 (Preset.friOk_ultraZkLb5 hfri) hadm hnum
      (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.ultraCompact400KBZkLb5` for key bytes without
fixed traces passing the key checks**. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZkLb5_noFixed_checked_plain_field_base
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZkLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1UltraZkLb5_noFixed_checked_plain_field_baseWith
    (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base_tight`, for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base_tightWith
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZkLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks,
    (verifyCompactSingleBytes_soundness_lb5_imported_plain_field_base_tightWith (qlog := qlog))
      Lb5OneShardPreset.ultraZkLb5 hdec hw hck hks hT hroot hs1 (Preset.friOk_ultraZkLb5 hfri)
      hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.ultraCompact400KBZkLb5` for key bytes and
fixed traces passing the key checks, tight bound**. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .ultraZkLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base_tightWith
    (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1UltraZkLb5_noFixed_checked_plain_field_base_tight`, for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZkLb5_noFixed_checked_plain_field_base_tightWith
    {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZkLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_lb5_noFixed_plain_field_base_tightWith (qlog := qlog))
      Lb5OneShardPreset.ultraZkLb5 hw hck hks hnf hs1 (Preset.friOk_ultraZkLb5 hfri) hadm hnum
      (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.ultraCompact400KBZkLb5` for key bytes without
fixed traces passing the key checks, tight bound**. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZkLb5_noFixed_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .ultraZkLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1UltraZkLb5_noFixed_checked_plain_field_base_tightWith
    (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base`, for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fastLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks,
    (verifyCompactSingleBytes_soundness_lb5_imported_plain_field_baseWith (qlog := qlog))
      Lb5OneShardPreset.fastLb5 hdec hw hck hks hT hroot hs1 (Preset.friOk_fastLb5 hfri)
      hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBFastLb5` for key bytes and
fixed traces passing the key checks**. -/
theorem verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fastLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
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
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_baseWith
    (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1FastLb5_noFixed_checked_plain_field_base`, for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1FastLb5_noFixed_checked_plain_field_baseWith
    {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fastLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_lb5_noFixed_plain_field_baseWith (qlog := qlog))
      Lb5OneShardPreset.fastLb5 hw hck hks hnf hs1 (Preset.friOk_fastLb5 hfri) hadm hnum
      (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBFastLb5` for key bytes without
fixed traces passing the key checks**. -/
theorem verifyCompactSingleBytes_soundness_ep1FastLb5_noFixed_checked_plain_field_base
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fastLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1FastLb5_noFixed_checked_plain_field_baseWith
    (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base_tight`, for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base_tightWith
    {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fastLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOfWith (qlog := qlog) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  obtain ⟨k, sys, hdec, hks, hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  exact ⟨k, sys, hdec, hks,
    (verifyCompactSingleBytes_soundness_lb5_imported_plain_field_base_tightWith (qlog := qlog))
      Lb5OneShardPreset.fastLb5 hdec hw hck hks hT hroot hs1 (Preset.friOk_fastLb5 hfri)
      hadm hnum (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBFastLb5` for key bytes and
fixed traces passing the key checks, tight bound**. -/
theorem verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported .fastLb5 vkBytes T false true = true) :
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
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, fixedSingleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base_tightWith
    (qlog := Stark.quotientLog) (hchk := hchk)

/-- `verifyCompactSingleBytes_soundness_ep1FastLb5_noFixed_checked_plain_field_base_tight`, for any `qlog`. -/
theorem verifyCompactSingleBytes_soundness_ep1FastLb5_noFixed_checked_plain_field_base_tightWith
    {qlog : Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fastLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOfWith (qlog := qlog) G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOfWith (qlog := qlog) G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  obtain ⟨sys, hks, hw, hck, hnf, hsys⟩ := keyChecksOneShardNoFixed_spec hchk
  obtain ⟨hfri, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hks, fun G c p => (verifyCompactSingleBytesOf_congr_keyWith (qlog := qlog)) (hdec.trans hdec'.symm) c p,
    (verifyCompactSingleBytes_soundness_lb5_noFixed_plain_field_base_tightWith (qlog := qlog))
      Lb5OneShardPreset.fastLb5 hw hck hks hnf hs1 (Preset.friOk_fastLb5 hfri) hadm hnum
      (hpl rfl) default⟩

/-- **`Profile.verifyCompactSingleBytes` at `FriParams.compact400KBFastLb5` for key bytes without
fixed traces passing the key checks, tight bound**. -/
theorem verifyCompactSingleBytes_soundness_ep1FastLb5_noFixed_checked_plain_field_base_tight
    {P : Profile} {vkBytes : ByteArray} {k : Key} (hdec : decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed .fastLb5 k true = true) :
    ∃ sys, k.toSystem = some sys ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W) := by
  simp only [verifyCompactSingleBytesOf_eq_with, singleCheckOf_eq_with]
  exact verifyCompactSingleBytes_soundness_ep1FastLb5_noFixed_checked_plain_field_base_tightWith
    (qlog := Stark.quotientLog) (hdec := hdec) (hchk := hchk)

end Cryptix.CertiFRI.P3.KeyChecked
