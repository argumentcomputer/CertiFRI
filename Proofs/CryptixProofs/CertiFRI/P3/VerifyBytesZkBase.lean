import CryptixProofs.CertiFRI.Exec.Stark.BaseFieldZk
import CryptixProofs.CertiFRI.P3.VerifyBytesZkIntBalance

/-!
# Byte-level soundness of the one-shard hiding verifier with base-field traces

The byte-level theorems of `P3/VerifyBytesZkIntBalance.lean` for keys without fixed traces and for
single proofs, with every coordinate of the tuple of the shard of Goldilocks coefficients
(`TupleBaseZk`); in particular the trace columns are Goldilocks-valued on the trace domain
(`TupleBaseZk.eval_gen_pow`). The bounds and hypotheses are unchanged: at `ultraCompact400KBZk`
the agreement of the ideal theorems is `θ = 37/128` and the blowup `2 ^ 4`, so `1 < θ · 2 ^ 4`,
and the first domain of the hiding shape of an accepted shard is within the two-adic subgroup of
Goldilocks (`maxLogDegree + 5 ≤ 31` for a hiding key at `logBlowup = 4`).

## Main results

* `verifyBytesZk_oneShard_soundness_v6zk_field_base_sq`,
  `verifyBytesZk_oneShard_soundness_v6zk_int_base_sq`: keys without fixed traces.
* `verifyBytesZkSingle_soundness_v6zk_field_base_sq`,
  `verifyBytesZkSingle_soundness_v6zk_int_base_sq`: single proofs.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- The first domain of the hiding shape of a header of a hiding key at `logBlowup = 4` and its
agreement `37/128` at `ultraCompact400KBZk`. -/
theorem heights_ultraCompact400KBZk {sys : System Goldilocks Digest}
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (htwo5 : sys.maxLogDegree + 5 ≤ 31) :
    sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks) ∧
      1 < (37 / 128 : ℝ) * 2 ^ sys.fri.logBlowup := by
  have hlb4 : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  rw [hlb4]
  refine ⟨?_, by norm_num⟩
  show sys.maxLogDegree + 1 + 4 ≤ 32
  omega

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard,
with lookup balance in the field, the sender bound and base-field traces, charging the squeeze
queries.** The hypotheses and the bound of `verifyBytesZk_oneShard_soundness_v6zk_field_sq`; the
event is that an accepted batch fails `OneShardStatementHoldsFieldLiftBaseZk` at the bounds of
the profile. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_field_base_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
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
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftBaseZk starkModel sys P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwo5 := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_soundness_v6zk_oneShard_sq hk hs hfriP hshards1
    hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun l' f => ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  obtain ⟨hf, b, hb, hchk⟩ := verifyBytesZkOf_batchCheck hk hs hacc
  have hbo : zkBatchOf (output out.1).2.2 = b := by simp [zkBatchOf, hb]
  obtain ⟨hdr, proof, hhdr, hproof⟩ := single_of_batchCheckZkOf hma hshards1 hchk
  obtain ⟨htwo, hθ⟩ := heights_ultraCompact400KBZk (hf.trans hfriP) htwo5
  rw [hbo] at hbad ⊢
  by_contra hnv
  exact hbad (oneShardStatementHoldsFieldLiftBaseZk_of_not_violates hhdr hproof
    (preOk_of_batchCheckZkOf hma hchk) hheightOk htwo hθ hnv)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard,
with integer lookup balance and base-field traces, charging the squeeze queries.** The
hypotheses of `verifyBytesZk_oneShard_soundness_v6zk_int_sq`; the event is that an accepted batch
fails `OneShardStatementHoldsIntBaseZk` at the bounds of the profile. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_int_base_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hshards1 : P.bounds.shards = 1) (hlb : key.key.params.logBlowup = 4)
    (hcap : 0 < sys.fri.maxLogArity)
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
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsIntBaseZk starkModel sys P.bounds
                (zkBatchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM adv fun a => zkBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss c N Q := by
  intro N c SQ
  have := fp3Model_charP
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_field_base_sq hk hs
    hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey ((verifyBytesZkOf_preOk hk hs hma hacc).2.2 hstmt))

end Cryptix.CertiFRI.P3.VerifyBytesZkSound

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim TranscriptSimZk ByteFaithful Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3.Exec

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk`, with
lookup balance in the field, the sender bound and base-field traces, charging the squeeze
queries.** The hypotheses and the bound of `verifyBytesZkSingle_soundness_v6zk_lookups_sq`; the
event is that an accepted single proof fails `OneShardStatementHoldsFieldLiftBaseZk` at the
bounds of the profile. -/
theorem verifyBytesZkSingle_soundness_v6zk_field_base_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftBaseZk starkModel sys P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  have htwo5 := ZkKey.maxLogDegree_add_five_le_of_toSystem hs hlb
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_lookups_sq hk hs hfriP hlb
    hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun l' f => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  obtain ⟨hf, hchk⟩ := verifyBytesZkSingleOf_singleCheck hk hs hacc
  obtain ⟨htwo, hθ⟩ := VerifyBytesZkSound.heights_ultraCompact400KBZk (hf.trans hfriP) htwo5
  by_contra hnv
  exact hbad (oneShardStatementHoldsFieldLiftBaseZk_of_not_singleViolates
    (preOk_of_singleCheckZkOf hma hchk) hheightOk htwo hθ hnv)

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk`, with
integer lookup balance and base-field traces, charging the squeeze queries.** The hypotheses of
`verifyBytesZkSingle_soundness_v6zk_int_sq`; the event is that an accepted single proof fails
`OneShardStatementHoldsIntBaseZk` at the bounds of the profile. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_int_base_sq {P : Profile} {vkBytes : ByteArray}
    {key : ZkKey} {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : key.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsIntBaseZk starkModel sys P.bounds
                (zkSingleOf (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 + hybridLoss 12 N Q := by
  intro N SQ
  have := fp3Model_charP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_field_base_sq hk hs hfriP
    hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey (verifyBytesZkSingleOf_statementOk hk hs hacc hstmt))

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
