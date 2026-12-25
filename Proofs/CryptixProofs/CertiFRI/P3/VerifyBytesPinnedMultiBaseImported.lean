import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiBase
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseImported

/-!
# Variable-arity soundness for an imported key, from runnable checks

The statement of `verifyBytesPinned_soundness_v6_569_imported_plain_base`
(`P3/VerifyBytesPinnedBaseImported.lean`) for profiles that fold with variable arity, at the two
`EP1` presets `FriParams.compact400KBBalanced` (`L = 8`) and `FriParams.ultraCompact400KBZk`
(`L = 10`, ordinary proof shape). For key bytes `vkBytes` decoding to a key `k` whose commitment
is the single root `FixedKeygen.fixedRoot sys T`, the keyed theorem of
`P3/VerifyBytesPinnedMultiBase.lean` is about `k` itself: key generation from `T` against keyed
BLAKE3 produces `k`, every run whose final log agrees with keyed BLAKE3 hands the adversary `k`,
and the verifier reads `vkBytes` as the bytes of `k`. See `P3/VerifyBytesPinnedBaseImported.lean`
for what this means in the random-oracle model.

## Main results

* `verifyBytesPinned_soundness_ep1Balanced_imported_plain_base`,
  `verifyBytesPinned_soundness_ep1UltraZk_imported_plain_base`: the four items of
  `verifyBytesPinned_soundness_v6_569_imported_plain_base` for the statement with base-field
  tables and integer balance (`BatchStatementHoldsPlainBase`), at the bound
  `(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
  + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
  `M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQ`, `c = S + 11`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedImported

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedMultiKeyed

/-- **Soundness for an imported key at `FriParams.compact400KBBalanced`, from runnable checks,
with base-field tables.**

Let `vkBytes` decode to a key `k` that fits the wire format, passes its checks and describes the
pinned system `sys`, let the fixed traces `T` pass the shape check, and let the commitment of `k`
be the single root `FixedKeygen.fixedRoot sys T`. Let `sys` and the profile pass the checks of
`verifyBytesPinned_soundness_ep1Balanced_keyed_plain_base` (FRI parameters
`compact400KBBalanced`, an admissible key at `L = 8`, integer balance, statement checks, plain
constraints). Then:

1. `k` is the key that key generation from `T` produces against keyed BLAKE3, and
   `keyWith k (FixedKeygen.fixedRoot sys T) = k`;
2. on every run of the experiment `byteExperiment _ (keyedAdversary k sys T adv) _` whose final
   log agrees with keyed BLAKE3, the generated key is `k`;
3. the byte-level verifier reads `vkBytes` as the bytes of `k`;
4. in the experiment that generates the key from `T` and gives its bytes to an adversary with at
   most `Q` queries, the probability that the verifier accepts the generated key with the
   adversary's claims, messages and proof while the decoded preamble fails
   `BatchStatementHoldsPlainBase` (base-field tables, constraints on every row in `ZMod p`, the
   fixed columns equal to `T`, integer lookup balance) is at most
   `(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
   + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
   `M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQueriesPinnedSponge`, `c = S + 11`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_imported_plain_base {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesPinnedOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hsys := toPinnedSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨hkd, ?_, fun verifyM adv attempt out l hout hG => ?_, fun G c m p =>
    verifyBytesPinnedOf_congr_key (hdec.trans hdec'.symm) c m p, ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot k sys T hout hG, hkd]
  · exact verifyBytesPinned_soundness_ep1Balanced_keyed_plain_base
      (sys := sys.withFixedCommit default) hw hck' (hsys default) hT hfri hadm hpinOk hmainOk
      hkey hstmt hplainC s₀

/-- **Soundness for an imported key at the FRI parameters of `FriParams.ultraCompact400KBZk`,
from runnable checks, with base-field tables**: items 1 to 4 of
`verifyBytesPinned_soundness_ep1Balanced_imported_plain_base`, with the checks of
`verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_base` (an admissible key at `L = 10`), on the
ordinary (non-hiding) proof shape. The bound is
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_imported_plain_base {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesPinnedOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hsys := toPinnedSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdec' : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨hkd, ?_, fun verifyM adv attempt out l hout hG => ?_, fun G c m p =>
    verifyBytesPinnedOf_congr_key (hdec.trans hdec'.symm) c m p, ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot k sys T hout hG, hkd]
  · exact verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_base
      (sys := sys.withFixedCommit default) hw hck' (hsys default) hT hfri hadm hpinOk hmainOk
      hkey hstmt hplainC s₀

end Cryptix.CertiFRI.P3.VerifyBytesPinnedImported
