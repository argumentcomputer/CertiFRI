import CryptixProofs.CertiFRI.P3.VerifyCompactZkBytes
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleImported

/-!
# Hiding compact proofs for an imported key

The theorems for hiding key bytes produced elsewhere (`P3/VerifyBytesZkSingleImported.lean`), for
the compact verifier `Profile.verifyCompactZkBytes`: under runnable checks on the key bytes, the
fixed traces `T` and the profile,

1. the key generated from `T` against keyed BLAKE3 is the decoded key `k`;
2. on every run of the experiment whose final log agrees with keyed BLAKE3, the key the adversary
   received is `k`;
3. the compact verifier reads `vkBytes` exactly as the bytes of `k`
   (`verifyCompactZkBytesOf_congr_key`);
4. the bound of the keyed theorem for compact bytes holds for the experiment that generates the
   key from `T`.

## Main results

* `verifyCompactZkBytes_soundness_v6zk_imported_field_sq`, statement
  `OneShardStatementHoldsFieldFixedZk`;
* `verifyCompactZkBytes_soundness_v6zk_imported_plain_field_sq`, statement
  `OneShardStatementHoldsFieldPlainFixedZk`, for plain zeros;
* `verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_sq`, statement
  `OneShardStatementHoldsFieldPlainFixedBaseZk`: Goldilocks tables of the fixed and main traces on
  which every zero vanishes on every row.

All at `ultraCompact400KBZk`, at the bound of the keyed theorems,
`(5 M₀ + SQ) · (3/4) / 2 ^ 128 + 3 (12 M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + hybridLoss 12 (N_T + N) (N_T + Q)`.
-/

namespace Cryptix.CertiFRI.P3.VerifyCompactZkBytes

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  VerifyBytesZkKeyed VerifyBytesZkSingleKeyed VerifyBytesZkSingleSound VerifyBytesZkSingleImported
  CompactZkTransfer

/-- **Two key bytes that decode to the same key, and that the hiding single-proof verifier reads
alike, are read alike by the compact verifier.** -/
theorem verifyCompactZkBytesOf_congr_key {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes vkBytes' : ByteArray} {k : ZkKey} (h₁ : decodeZkKey vkBytes = some k)
    (h₂ : decodeZkKey vkBytes' = some k)
    (h : ∀ claimsBytes proofBytes : ByteArray,
      P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
        P.verifyBytesZkSingleOf G vkBytes' claimsBytes proofBytes)
    (claimsBytes compactBytes : ByteArray) :
    P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
      P.verifyCompactZkBytesOf G vkBytes' claimsBytes compactBytes := by
  unfold Profile.verifyCompactZkBytesOf
  rw [h₁, h₂]
  rcases hb : compactZkToSingleBytes k compactBytes with _ | pb <;> simp only [hb]
  exact h claimsBytes pb

/-- The decoded imported key reads back from its own bytes. -/
theorem decodeZkKey_encodeZkKey_of_root {k : ZkKey} {d : Digest} (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hroot : k.key.preprocessedCommit = some #[d]) :
    decodeZkKey (encodeZkKey k) = some k :=
  decodeZkKey_encodeZkKey k (by rw [← zkKeyWith_eq_self hroot]; exact zkKeyWith_wireOk hw hrw hml _)
    hck

/-- The template with any commitment passes the key checks when the imported key does. -/
theorem zkKeyWith_check_of_root {k : ZkKey} {d : Digest} (hck : k.check = true)
    (hroot : k.key.preprocessedCommit = some #[d]) :
    (KeygenZk.zkKeyWith k default).check = true := by
  rw [zkKeyWith_check k default d, zkKeyWith_eq_self hroot]
  exact hck

/-- **Soundness of the hiding compact verifier for an imported key**: the checks and the bound of
`verifyBytesZkSingle_soundness_v6zk_imported_field_sq`, for compact bytes. -/
theorem verifyCompactZkBytes_soundness_v6zk_imported_field_sq {P : Profile} {vkBytes : ByteArray}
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
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactZkBytesOf G (encodeZkKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T
                (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨h₁, h₂, h₃, h₄, verifyM, hv, hb⟩ :=
    verifyBytesZkSingle_soundness_v6zk_imported_field_sq hdec hw hrw hml hck hks hT hroot hfix1
      hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  have hck' := zkKeyWith_check_of_root hck hroot
  exact ⟨h₁, h₂, h₃,
    fun G => verifyCompactZkBytesOf_congr_key hdec
      (decodeZkKey_encodeZkKey_of_root hw hrw hml hck hroot) (h₄ G),
    verifyM, hv, fun A adv Q hadv output =>
      compactZk_keyed_transfer (decodeZkKey_zkKeyWith hw hrw hml hck')
        (fun a => ¬ OneShardStatementHoldsFieldFixedZk starkModel sys T a.preamble)
        (hb A adv Q hadv) output⟩

/-- **Soundness of the hiding compact verifier for an imported key with plain zeros**: the checks
and the bound of `verifyBytesZkSingle_soundness_v6zk_imported_plain_field_sq`, for compact bytes. -/
theorem verifyCompactZkBytes_soundness_v6zk_imported_plain_field_sq {P : Profile}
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
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactZkBytesOf G (encodeZkKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨h₁, h₂, h₃, h₄, verifyM, hv, hb⟩ :=
    verifyBytesZkSingle_soundness_v6zk_imported_plain_field_sq hdec hw hrw hml hck hks hT hroot
      hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hplainC s₀
  have hck' := zkKeyWith_check_of_root hck hroot
  exact ⟨h₁, h₂, h₃,
    fun G => verifyCompactZkBytesOf_congr_key hdec
      (decodeZkKey_encodeZkKey_of_root hw hrw hml hck hroot) (h₄ G),
    verifyM, hv, fun A adv Q hadv output =>
      compactZk_keyed_transfer (decodeZkKey_zkKeyWith hw hrw hml hck')
        (fun a => ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T a.preamble)
        (hb A adv Q hadv) output⟩

/-- **Soundness of the hiding compact verifier for an imported key with plain zeros and
base-field tables**: the checks of `verifyCompactZkBytes_soundness_v6zk_imported_plain_field_sq`;
the event is that an accepted compact proof on the generated key fails
`OneShardStatementHoldsFieldPlainFixedBaseZk` for `T`, from
`verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_sq`. Same bound. -/
theorem verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_sq {P : Profile}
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
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactZkBytesOf G (encodeZkKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                Goldilocks.toZMod P.bounds
                (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ :=
    verifyCompactZkBytes_soundness_v6zk_imported_plain_field_sq hdec hw hrw hml hck hks hT hroot
      hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hplainC s₀
  exact ⟨h₁, h₂, h₃, h₄,
    verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_sq (sys := sys.withFixedCommit default)
      hw hrw hml (zkKeyWith_check_of_root hck hroot) (toSystem_zkKeyWith hks hroot default) hT hfix1
      hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hplainC s₀⟩

end Cryptix.CertiFRI.P3.VerifyCompactZkBytes
