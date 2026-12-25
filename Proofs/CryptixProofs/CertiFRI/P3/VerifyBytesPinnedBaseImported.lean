import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseKeyed
import CryptixProofs.CertiFRI.P3.FixedKeygenEq

/-!
# Soundness for an imported key, from runnable checks

The keyed theorems (`P3/VerifyBytesPinnedKeyed.lean` and its variants) are about a key generated
inside the experiment: key generation hashes the low-degree extensions of the fixed traces `T`
into a root `d` by oracle queries, and the adversary receives the bytes of `keyWith k₀ d`. A
consumer holds key bytes `vkBytes` produced elsewhere. This file states, for such bytes, the
checks under which the keyed theorem is about them, all of them runnable:

* `decodeKey vkBytes = some k`, `k.wireOk`, `k.check`, `k.toPinnedSystem = some sys`;
* `fixedTraceOk sys T`, and `k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]`: the
  key commits to the root that `FixedKeygen.fixedRoot` computes from `T` with keyed BLAKE3;
* the key and profile checks of the keyed theorem, on `sys`.

## What "the adversary receives the real key" means

In the random-oracle model the hash function is a uniformly random oracle, and the root of `T`
is the answer of the oracle queries of key generation: it is a random variable of the
experiment, not the BLAKE3 root. A key fixed before the oracle is drawn commits to the fixed
traces only up to the event that its root is an oracle answer, which has negligible probability:
for such a key the theorem would say nothing about the fixed columns. The statement that is true
and meaningful is therefore about the key generation algorithm, run inside the experiment:

1. the key generated from `T` against keyed BLAKE3 is `k` itself
   (`(keygenBytes k sys T).run keyedDigest = encodeKey k`, `keyWith k (fixedRoot sys T) = k`);
2. on every run of the experiment whose final log agrees with keyed BLAKE3, the key the
   adversary received is `k` (`keyWith k d = k` for the generated root `d`);
3. the verifier reads `vkBytes` exactly as the bytes of `k`
   (`verifyBytesPinnedOf G vkBytes = verifyBytesPinnedOf G (encodeKey k)` for every oracle);
4. the bound of the keyed theorem holds for the experiment that generates the key from `T`.

Instantiating the oracle with keyed BLAKE3 is the usual random-oracle heuristic; under it the key
of the experiment is `k` (1, 2) and the verifier is the one run on `vkBytes` (3).

## Main result

* `verifyBytesPinned_soundness_v6_569_imported_plain_base`: items 1 to 4 for the statement with
  base-field tables and balance over the integers (`BatchStatementHoldsPlainBase`), at the bound
  `(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
  + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`,
  `M₀ = (N_T + Q) + (N_T + N)`, `SQ = S · shardQ`, `c = S + 11`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedImported

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed

/-- `verifyBytesPinnedOf_congr_key`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinnedOf_congr_keyWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {a b : ByteArray} (h : decodeKey a = decodeKey b)
    (claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesPinnedOfWith qlog G a claimsBytes messagesBytes proofBytes =
      P.verifyBytesPinnedOfWith qlog G b claimsBytes messagesBytes proofBytes := by
  unfold Profile.verifyBytesPinnedOfWith
  rw [h]

/-- The byte-level verifier reads the key bytes only through `decodeKey`. -/
theorem verifyBytesPinnedOf_congr_key {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {a b : ByteArray} (h : decodeKey a = decodeKey b)
    (claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesPinnedOf G a claimsBytes messagesBytes proofBytes =
      P.verifyBytesPinnedOf G b claimsBytes messagesBytes proofBytes :=
  verifyBytesPinnedOf_congr_keyWith (qlog := Stark.quotientLog) (h := h)
    (claimsBytes := claimsBytes) (messagesBytes := messagesBytes) (proofBytes := proofBytes) ..

/-- A key whose commitment is the single root `d` is `keyWith k d`. -/
theorem keyWith_eq_self {k : Key} {d : Digest} (hc : k.preprocessedCommit = some #[d]) :
    keyWith k d = k := by
  cases k
  simp_all [keyWith]

/-- A key with the single root `d` and pinned system `sys`: the key with any root `d'` has the
pinned system `sys.withFixedCommit d'`. -/
theorem toPinnedSystem_keyWith {k : Key} {sys : System Goldilocks Digest} {d : Digest}
    (hks : k.toPinnedSystem = some sys) (hc : k.preprocessedCommit = some #[d]) (d' : Digest) :
    (keyWith k d').toPinnedSystem = some (sys.withFixedCommit d') := by
  unfold Key.toPinnedSystem Key.buildSystem at hks ⊢
  by_cases h₁ : k.params.stage1Pinning = true <;> by_cases h₂ : (k.params.capHeight != 0) = true
  all_goals simp only [keyWith, h₁, h₂, hc, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at hks ⊢
  cases hks
  rfl

/-- **Soundness for an imported key, from runnable checks, with base-field tables.**

Let `vkBytes` decode to a key `k` that fits the wire format, passes its checks and describes the
pinned system `sys`, let the fixed traces `T` pass the shape check, and let the commitment of `k`
be the single root `FixedKeygen.fixedRoot sys T`, the keyed BLAKE3 root of the low-degree
extensions of `T`. Let `sys` and the profile pass the checks of
`verifyBytesPinned_soundness_v6_569_keyed_plain_base`. Then:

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
theorem verifyBytesPinned_soundness_v6_569_imported_plain_base {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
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
  · exact verifyBytesPinned_soundness_v6_569_keyed_plain_base (sys := sys.withFixedCommit default)
      hw hck' (hsys default) hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt hplainC s₀

end Cryptix.CertiFRI.P3.VerifyBytesPinnedImported
