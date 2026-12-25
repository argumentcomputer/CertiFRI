import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleImportedBase
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleZkSound
import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast
import Cryptix.CertiFRI.P3.ZkKeyChecks

/-!
# What the checker of imported hiding keys gives

`Profile.zkKeyChecksSingleImported` (`Cryptix/CertiFRI/P3/ZkKeyChecks.lean`) runs, on hiding key bytes, fixed
traces and a profile at a preset, the checks that the imported-key theorems for hiding single
proofs assume. This file proves that a checker that returns `true` gives every hypothesis of those
theorems (`ZkImportedHyps`), and restates the imported-key theorems at `ultraCompact400KBZk` with
the checker as their only hypothesis on the key, the fixed traces and the profile.

## Main results

* `zkKeyChecksSingleImported_sound`: the checker gives `ZkImportedHyps`.
* `verifyBytesZkSingle_soundness_v6zk_imported_{field_base,int_base,plain_field_base,
  plain_int_base}_sq_checked`: the imported-key theorems under the checker.
-/

namespace Cryptix.CertiFRI.P3.ZkKeyChecksSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  VerifyBytesZkKeyed VerifyBytesZkSingleKeyed VerifyBytesZkSingleSound VerifyBytesZkSingleImported

/-! ## The definitions the checks read -/

theorem fri_ultra : HidingPreset.ultra.fri = FriParams.ultraCompact400KBZk := rfl

theorem fri_balanced : HidingPreset.balanced.fri = FriParams.compact400KBBalanced := rfl

theorem fri_fast : HidingPreset.fast.fri = FriParams.compact400KBFast := rfl

theorem fri_ultraLb5 : HidingPreset.ultraLb5.fri = FriParams.ultraCompact400KBZkLb5 := rfl

theorem fri_balancedLb5 : HidingPreset.balancedLb5.fri = FriParams.compact400KBBalancedLb5 := rfl

theorem fri_fastLb5 : HidingPreset.fastLb5.fri = FriParams.compact400KBFastLb5 := rfl

/-- The executable shape check of the fixed traces of a hiding key is `fixedTraceOkZk`. -/
theorem fixedTraceOk_zkFixedView (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    KeyChecks.fixedTraceOk (ZkKeyChecks.zkFixedView sys) T = fixedTraceOkZk sys T :=
  rfl

/-- The executable key check of integer balance for one shard is `oneShardBalanceKeyOk`. -/
theorem balanceKeyOk_oneShardBounds (B : BatchBounds) (sys : System Goldilocks Digest) :
    Model.balanceKeyOk Goldilocks.order (KeyChecks.oneShardBounds sys B) sys =
      oneShardBalanceKeyOk Goldilocks.order B sys :=
  rfl

/-! ## The hypotheses -/

/-- **The hypotheses of the imported-key theorems for hiding single proofs**, on the key bytes
`vkBytes` decoding to `k` with system `sys`, the fixed traces `T` and the profile `P` at the preset
`pre`; with `balance`, those of integer balance; with `plain`, plain zeros. -/
structure ZkImportedHyps (P : Profile) (pre : HidingPreset) (vkBytes : ByteArray) (k : ZkKey)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (balance plain : Bool) :
    Prop where
  hdec : decodeZkKey vkBytes = some k
  hw : k.key.wireOk = true
  hrw : k.randomizerWidth < 65536
  hml : k.minLogDegree < 65536
  hck : k.check = true
  hks : k.toSystem = some sys
  hT : fixedTraceOkZk sys T = true
  hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]
  hfix1 : ((List.range sys.circuits.size).any fun ci =>
    (sys.preprocessedIndices.getD ci none).isSome) = true
  hfriP : P.fri = pre.fri
  hlb : k.key.params.logBlowup = pre.fri.logBlowup
  hcap : 0 < sys.fri.maxLogArity
  hplain : ∀ c ∈ sys.circuits, c.LookupsPlain
  hfixed : sys.FixedOk
  hheightOk : sys.HeightOk
  hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order
  hB : 4 * 2 ^ 128 * (pre.listBound * (2 * itemBound sys P.bounds.toBounds)) ≤
    3 * Goldilocks.order ^ 3
  hG : 4 * 2 ^ 128 * (pre.listBound * (2 * itemBound sys P.bounds.toBounds *
    lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3
  hC : 4 * 2 ^ 128 * (pre.listBound * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3
  hZ : 4 * 2 ^ 128 * (pre.listBound * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
    3 * Goldilocks.order ^ 3
  hkey : balance = true → oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true
  hstmt : balance = true → P.statementChecks = true
  hplainC : plain = true → Admissible.constraintsPlainOk sys = true

/-- **The checker gives every hypothesis of the imported-key theorems.** -/
theorem zkKeyChecksSingleImported_sound {P : Profile} {pre : HidingPreset} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.zkKeyChecksSingleImported pre vkBytes T balance plain = true) :
    ∃ k sys, ZkImportedHyps P pre vkBytes k sys T balance plain := by
  unfold Profile.zkKeyChecksSingleImported at h
  split at h
  · cases h
  · rename_i k hk
    split at h
    · cases h
    · rename_i sys hs
      simp only [ZkKeyChecks.keyOk, ZkKeyChecks.sysOk, ZkKeyChecks.hasFixed, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw, hrw⟩, hml⟩, hck⟩, hT⟩, hfix1⟩, hroot⟩,
        ⟨⟨⟨⟨⟨⟨⟨⟨hfri, hlb⟩, hcap⟩, hpl⟩, hfx⟩, hho⟩, hnum⟩, hbal⟩, hpc⟩⟩, -⟩ := h
      obtain ⟨hC, hZ, hB, hG, hNp⟩ := Admissible.numericOkZk_sound hnum
      have hbal' : balance = true →
          oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true ∧
            P.statementChecks = true := fun hb => by
        rw [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hbal
        exact hbal
      have hpc' : plain = true → Admissible.constraintsPlainOk sys = true := fun hp => by
        rw [hp, Bool.not_true, Bool.false_or] at hpc
        exact hpc
      exact ⟨k, sys, hk, hw, hrw, hml, hck, hs, hT, hroot, hfix1, hfri, hlb, hcap,
        Admissible.lookupsPlainOk_sound hpl, Admissible.fixedOk_sound hfx,
        Admissible.heightOk_sound hho, hNp, hB, hG, hC, hZ, fun hb => (hbal' hb).1,
        fun hb => (hbal' hb).2, hpc'⟩

/-! ## The imported-key theorems under the checker -/

/-- **Soundness of the hiding single-proof verifier for imported key bytes that pass the checker,
with lookup balance in the field, the sender bound and base-field tuples**:
`verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq` with the checker at
`ultraCompact400KBZk` as the only hypothesis on the key bytes, the fixed traces and the
profile. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq_checked {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks} {balance plain : Bool}
    (hchk : P.zkKeyChecksSingleImported .ultra vkBytes T balance plain = true) :
    ∃ (k : ZkKey) (sys : System Goldilocks Digest),
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ImportedKeyFactsZk k sys T ∧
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
                ¬ OneShardStatementHoldsFieldLiftFixedBaseZk starkModel sys T P.bounds
                  (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  exact ⟨k, sys, H.hdec, H.hks,
    verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq H.hdec H.hw H.hrw H.hml H.hck H.hks
      H.hT H.hroot H.hfix1 H.hfriP H.hlb H.hcap H.hplain H.hfixed H.hheightOk H.hNp H.hB H.hG
      H.hC H.hZ default⟩

/-- **Soundness of the hiding single-proof verifier for imported key bytes that pass the checker
with `balance`, with integer lookup balance and base-field tuples**:
`verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq` under the checker. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq_checked {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks} {plain : Bool}
    (hchk : P.zkKeyChecksSingleImported .ultra vkBytes T true plain = true) :
    ∃ (k : ZkKey) (sys : System Goldilocks Digest),
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ImportedKeyFactsZk k sys T ∧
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
                ¬ OneShardStatementHoldsIntFixedBaseZk starkModel sys T P.bounds
                  (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  exact ⟨k, sys, H.hdec, H.hks,
    verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq H.hdec H.hw H.hrw H.hml H.hck H.hks
      H.hT H.hroot H.hfix1 H.hfriP H.hlb H.hcap H.hplain H.hfixed H.hheightOk H.hNp H.hB H.hG
      H.hC H.hZ (H.hkey rfl) (H.hstmt rfl) default⟩

/-- **Soundness of the hiding single-proof verifier for imported key bytes that pass the checker
with `plain`, with every zero enforced on every row, base-field tables and balance in the
field**: `verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq` under the checker. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq_checked {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks} {balance : Bool}
    (hchk : P.zkKeyChecksSingleImported .ultra vkBytes T balance true = true) :
    ∃ (k : ZkKey) (sys : System Goldilocks Digest),
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ImportedKeyFactsZk k sys T ∧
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
                ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                  Goldilocks.toZMod P.bounds
                  (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  exact ⟨k, sys, H.hdec, H.hks,
    verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq H.hdec H.hw H.hrw H.hml H.hck
      H.hks H.hT H.hroot H.hfix1 H.hfriP H.hlb H.hcap H.hplain H.hfixed H.hheightOk H.hNp H.hB
      H.hG H.hC H.hZ (H.hplainC rfl) default⟩

/-- **Soundness of the hiding single-proof verifier for imported key bytes that pass the checker
with `balance` and `plain`, with every zero enforced on every row, base-field tables and integer
lookup balance**: `verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq` under the
checker. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq_checked {P : Profile}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.zkKeyChecksSingleImported .ultra vkBytes T true true = true) :
    ∃ (k : ZkKey) (sys : System Goldilocks Digest),
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ImportedKeyFactsZk k sys T ∧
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
                ¬ OneShardStatementHoldsIntPlainFixedBaseZk starkModel sys T
                  Goldilocks.toZMod P.bounds
                  (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  exact ⟨k, sys, H.hdec, H.hks,
    verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq H.hdec H.hw H.hrw H.hml H.hck
      H.hks H.hT H.hroot H.hfix1 H.hfriP H.hlb H.hcap H.hplain H.hfixed H.hheightOk H.hNp H.hB
      H.hG H.hC H.hZ (H.hkey rfl) (H.hstmt rfl) (H.hplainC rfl) default⟩

end Cryptix.CertiFRI.P3.ZkKeyChecksSound
