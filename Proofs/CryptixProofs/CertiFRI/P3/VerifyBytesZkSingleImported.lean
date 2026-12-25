import CryptixProofs.CertiFRI.P3.KeygenZkEq
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-!
# Soundness of the hiding single-proof verifier for an imported key, from runnable checks

The keyed theorems for hiding single proofs (`P3/VerifyBytesZkSingleKeyed.lean`) are about a key
generated inside the experiment: key generation hashes the salted tree of the low-degree extensions
of the fixed traces `T` into a root `d` by oracle queries, and the adversary receives the bytes of
`KeygenZk.zkKeyWith k₀ d`. A consumer holds hiding key bytes `vkBytes` produced elsewhere. This file
states, for such bytes, the checks under which the keyed theorem is about them, all of them
runnable:

* `decodeZkKey vkBytes = some k`, `k.key.wireOk`, the randomizer width and the least log trace
  height below `2 ^ 16`, `k.check`, `k.toSystem = some sys`;
* `fixedTraceOkZk sys T`, and `k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]`: the
  key commits to the root that `KeygenZk.fixedRootZk` computes from `T` with keyed BLAKE3;
* the key and profile checks of the keyed theorem, on `sys`.

As for plain keys (`VerifyBytesPinnedImported`), the meaningful statement is about the key
generation algorithm run inside the experiment, the oracle instantiated with keyed BLAKE3 being the
random-oracle heuristic:

1. the key generated from `T` against keyed BLAKE3 is `k` itself
   (`(keygenRootZk sys T).run keyedBlake3 = KeygenZk.fixedRootZk sys T`,
   `KeygenZk.keygenZk k sys T = k`);
2. on every run of the experiment whose final log agrees with keyed BLAKE3, the key the
   adversary received is `k`;
3. the verifier reads `vkBytes` exactly as the bytes of `k`;
4. the bound of the keyed theorem holds for the experiment that generates the key from `T`.

## Main result

* `verifyBytesZkSingle_soundness_v6zk_imported_field_sq`: items 1 to 4 for the statement
  `OneShardStatementHoldsFieldFixedZk`, at the bound
  `(5 M₀ + SQ) · (3/4) / 2 ^ 128 + 3 (12 M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + hybridLoss 12 (N_T + N) (N_T + Q)`,
  `N_T = fixedRootQueriesZk`, `N = byteBatchQueries q 1`, `M₀ = (N_T + Q) + (N_T + N)`;
* `verifyBytesZkSingle_soundness_v6zk_imported_plain_field_sq`: the same with
  `OneShardStatementHoldsFieldPlainFixedZk`, for plain zeros.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  VerifyBytesZkKeyed VerifyBytesZkSingleKeyed VerifyBytesZkSingleSound

/-- The byte-level single-proof verifier reads the key bytes only through `decodeZkKey`. -/
theorem verifyBytesZkSingleOf_congr_key {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {a b : ByteArray} (h : decodeZkKey a = decodeZkKey b) (claimsBytes proofBytes : ByteArray) :
    P.verifyBytesZkSingleOf G a claimsBytes proofBytes =
      P.verifyBytesZkSingleOf G b claimsBytes proofBytes := by
  unfold Profile.verifyBytesZkSingleOf
  rw [h]

/-- A hiding key whose commitment is the single root `d` is `KeygenZk.zkKeyWith k d`. -/
theorem zkKeyWith_eq_self {k : ZkKey} {d : Digest} (hc : k.key.preprocessedCommit = some #[d]) :
    KeygenZk.zkKeyWith k d = k := by
  rcases k with ⟨key, rw, ml⟩
  cases key
  simp_all [KeygenZk.zkKeyWith]

/-- A hiding key with the single root `d` and system `sys`: the key with any root `d'` has the
system `sys.withFixedCommit d'`. -/
theorem toSystem_zkKeyWith {k : ZkKey} {sys : System Goldilocks Digest} {d : Digest}
    (hks : k.toSystem = some sys) (hc : k.key.preprocessedCommit = some #[d]) (d' : Digest) :
    (KeygenZk.zkKeyWith k d').toSystem = some (sys.withFixedCommit d') := by
  unfold ZkKey.toSystem Key.buildSystem at hks ⊢
  by_cases h₁ : k.key.params.stage1Pinning = true <;>
    by_cases h₂ : (k.key.params.capHeight != 0) = true
  all_goals simp only [KeygenZk.zkKeyWith, h₁, h₂, hc, ↓reduceIte, Bool.false_eq_true,
    reduceCtorEq] at hks ⊢
  cases hks
  rfl

/-- **Soundness of the hiding single-proof verifier for an imported key, from runnable checks.**

Let `vkBytes` decode to a hiding key `k` that fits the wire format, passes its checks and describes
the system `sys`, let the fixed traces `T` pass the shape check of a hiding key, and let the
commitment of `k` be the single root `KeygenZk.fixedRootZk sys T`, the keyed BLAKE3 root of the
salted tree of the low-degree extensions of `T`. Let `sys` and the profile pass the checks of
`verifyBytesZkSingle_soundness_v6zk_keyed_field_sq`. Then:

1. `k` is the key that key generation from `T` produces against keyed BLAKE3;
2. on every run of the experiment `byteExperiment _ (keyedAdversaryZk k sys T adv) _` whose final
   log agrees with keyed BLAKE3, the generated key is `k`;
3. the byte-level single-proof verifier reads `vkBytes` as the bytes of `k`;
4. in the experiment that generates the key from `T` and gives its bytes to an adversary with at
   most `Q` queries, the probability that the verifier accepts the generated key with the
   adversary's claims and proof while the preamble they describe fails
   `OneShardStatementHoldsFieldFixedZk` for `T` is at most
   `(5 M₀ + SQ) · (3/4) / 2 ^ 128 + 3 (12 M₀ + SQ + N_T) ^ 2 / 2 ^ 257
   + hybridLoss 12 (N_T + N) (N_T + Q)`, `N_T = fixedRootQueriesZk`, `N = byteBatchQueries q 1`,
   `M₀ = (N_T + Q) + (N_T + N)`, `SQ = shardQueriesPrunedSponge`. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_field_sq {P : Profile} {vkBytes : ByteArray}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOkZk sys T = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
    KeygenZk.keygenZk k sys T = k ∧
    (keygenRootZk sys T).run keyedBlake3 = KeygenZk.fixedRootZk sys T ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversaryZk k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedBlake3 x = y) → KeygenZk.zkKeyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes proofBytes : ByteArray),
      P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
        P.verifyBytesZkSingleOf G (encodeZkKey k) claimsBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  have hkd : KeygenZk.zkKeyWith k (KeygenZk.fixedRootZk sys T) = k := zkKeyWith_eq_self hroot
  have hsys := toSystem_zkKeyWith hks hroot
  have hck' : (KeygenZk.zkKeyWith k default).check = true := by
    rw [zkKeyWith_check k default (KeygenZk.fixedRootZk sys T), hkd]
    exact hck
  have hdec' : decodeZkKey (encodeZkKey k) = some k :=
    decodeZkKey_encodeZkKey k (by rw [← hkd]; exact zkKeyWith_wireOk hw hrw hml _) hck
  refine ⟨hkd, KeygenZkEq.run_keygenRootZk sys T, fun verifyM adv attempt out l hout hG => ?_,
    fun G c p => verifyBytesZkSingleOf_congr_key (hdec.trans hdec'.symm) c p, ?_⟩
  · rw [KeygenZkEq.keyedExperimentZk_root_eq_fixedRootZk k sys T hout hG, hkd]
  · exact verifyBytesZkSingle_soundness_v6zk_keyed_field_sq (sys := sys.withFixedCommit default)
      hw hrw hml hck' (hsys default) hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG
      hC hZ s₀

/-- **Soundness of the hiding single-proof verifier for an imported key with plain zeros**:
`verifyBytesZkSingle_soundness_v6zk_imported_field_sq` with the statement
`OneShardStatementHoldsFieldPlainFixedZk`, for a key whose zeros are plain
(`Admissible.constraintsPlainOk`). Same checks, same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_plain_field_sq {P : Profile}
    {vkBytes : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOkZk sys T = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    KeygenZk.keygenZk k sys T = k ∧
    (keygenRootZk sys T).run keyedBlake3 = KeygenZk.fixedRootZk sys T ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversaryZk k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedBlake3 x = y) → KeygenZk.zkKeyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes proofBytes : ByteArray),
      P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
        P.verifyBytesZkSingleOf G (encodeZkKey k) claimsBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨h₁, h₂, h₃, h₄, verifyM, hv, hbound⟩ :=
    verifyBytesZkSingle_soundness_v6zk_imported_field_sq hdec hw hrw hml hck hks hT hroot hfix1
      hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  exact ⟨h₁, h₂, h₃, h₄, verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hF => hE.2 (hF.plain hplainC)⟩) _ _).trans
      (hbound A adv Q hadv output)⟩

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported
