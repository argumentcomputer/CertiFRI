import CryptixProofs.CertiFRI.P3.GoldilocksExt3FixedZkBase
import CryptixProofs.CertiFRI.P3.VerifyBytesZkBase
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleKeyed

/-!
# Byte-level soundness of the hiding verifier for generated keys, with the sender bound, integer
balance and base-field traces

The byte-level theorems for hiding keys generated from fixed traces
(`verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq`, `P3/VerifyBytesZkKeyed.lean`;
`verifyBytesZkSingle_soundness_v6zk_keyed_field_sq`, `P3/VerifyBytesZkSingleKeyed.lean`) with the
ideal theorems that keep the base-field coefficients of the tuple
(`soundness_fixedZkBase_ultraCompact400KBZk_sq`,
`soundness_fixedZkSingleBase_ultraCompact400KBZk_sq`,
`P3/GoldilocksExt3FixedZkBase.lean`), and their corollaries. An accepted batch or single proof on a
generated key has a preamble within the bounds of the profile for the template's system
(`verifyBytesZkOf_keyed_preOk`, `verifyBytesZkSingleOf_keyed_preOk`), so the statements carry the
sender bound; with the key check `oneShardBalanceKeyOk Goldilocks.order P.bounds sys` on the
template's system and a profile that checks the statement, integer balance. Every theorem has the
bound and the hypotheses of the theorem it is derived from.

## Main results

* Batches: `verifyBytesZk_oneShard_soundness_v6zk_keyed_base_sq`,
  `verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_sq`,
  `verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_sq`.
* Single proofs: `verifyBytesZkSingle_soundness_v6zk_keyed_base_sq`,
  `verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_sq`,
  `verifyBytesZkSingle_soundness_v6zk_keyed_int_sq`,
  `verifyBytesZkSingle_soundness_v6zk_keyed_field_base_sq`,
  `verifyBytesZkSingle_soundness_v6zk_keyed_int_base_sq`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk VerifyBytesZkSound ByteLinkPinnedFixed

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard and
hiding keys generated from fixed traces, with lookup balance in the field and base-field tuples,
charging the squeeze queries.** The hypotheses and the bound of
`verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq`; the event is that an accepted batch on
the generated key fails `OneShardStatementHoldsFieldFixedBaseZk` for `T`. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedBatchTranscriptSimulationZkSq (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀ sys T
      hma hNp hfix1 le_rfl le_rfl s₀
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck
  have hsys := zkKeyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversaryZk k₀ sys T hadv
  let attempt : Digest × A → Digest × ZkBatch := fun p => (p.1, zkBatchOf (output p.2).2.2)
  let E : Digest × ZkBatch → Prop := fun a =>
    ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1)) (output out.1.2).1
          (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
        ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
          (zkBatchOf (output out.1.2).2.2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperimentZk k₀ sys T hout G hG
    obtain ⟨hchk, hf⟩ := fixedBatchCheckZkOf_of_verifyBytesZkOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)))
      (hybridLoss_nonneg c (NT + N) (NT + Q))
  have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
  have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
  have htwo : sys.maxLogDegree + 5 ≤ 31 := ZkKey.maxLogDegree_add_five_le_of_toSystem hks hlb
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    batchExperimentFixedZk s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
      P.bounds.toBounds (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversaryZk k₀ sys T adv)
    hadvK attempt E (fun a => BatchCoveredZk P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedBatchCheckZkOf, Bool.and_eq_true] at h
      exact ⟨batchCoveredZk_of_batchCheckZkOf h.2, hE⟩) cont hcont
  have hideal := soundness_fixedZkBase_ultraCompact400KBZk_sq P.bounds.toBounds s₀ sys hfri
    k₀.hidingParams saltEmbed T fixedSaltsZk hplain hfixed hheightOk htwo hshards1
    (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ hT le_rfl hslots (by norm_num)
    hcap (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt).bind cont =
      batchExperimentFixedZk s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
        P.bounds.toBounds (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt) attempt :=
    bind_batchExperimentFixedZk s₀ sys k₀.hidingParams hcap T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal) le_rfl
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard and
hiding keys generated from fixed traces, with lookup balance in the field, the sender bound and
base-field tuples.** The hypotheses and the bound of
`verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq`; the event is that an accepted batch on
the generated key fails `OneShardStatementHoldsFieldLiftFixedBaseZk` for `T` at the bounds of the
profile. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedBaseZk starkModel sys T P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.lift (verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).1)

/-- **Random-oracle soundness of `Profile.verifyBytesZk` at `ultraCompact400KBZk` for one shard and
hiding keys generated from fixed traces, with integer lookup balance and base-field tuples.** The
hypotheses of `verifyBytesZk_oneShard_soundness_v6zk_keyed_int_sq`; the event is that an accepted
batch on the generated key fails `OneShardStatementHoldsIntFixedBaseZk` for `T` at the bounds of
the profile. Same bound. -/
theorem verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk) (hshards1 : P.bounds.shards = 1)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedBaseZk starkModel sys T P.bounds
                (zkBatchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkBatchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss c (NT + N) (NT + Q) := by
  intro N NT SQ c
  have := fp3Model_charP
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hshards1 hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey ((verifyBytesZkOf_keyed_preOk hw hrw hml hck hks hma hacc).2 hstmt))

end Cryptix.CertiFRI.P3.VerifyBytesZkKeyed

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid IdealCoords TranscriptSim TranscriptSimZk
  ByteFaithful ChainCoupling ByteTranscript Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalk
  PinnedWalkFamily UnpinnedWalk UnpinnedWalkZk UnpinnedWalkZkSingle VerifyBytesZkSingleSound
  VerifyBytesZkKeyed ByteLinkPinnedFixed

/-- An accepted single proof on the bytes of a key generated from `k₀` has a preamble within the
bounds of the template's system, and, for a profile that checks the statement, claims passing
`statementOk` for the template's system. -/
theorem verifyBytesZkSingleOf_keyed_preOk {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys) (hma : P.multiArity = true)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {claimsBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) claimsBytes
      proofBytes = true) :
    PreOk sys P.bounds.toBounds (zkSingleOf claimsBytes proofBytes).preamble ∧
      (P.statementChecks = true →
        Model.statementOk sys (Model.preambleClaims (zkSingleOf claimsBytes proofBytes).preamble)
          (zkSingleOf claimsBytes proofBytes).preamble.messages = true) := by
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck
  have hsys := zkKeyWith_toSystem hks
  obtain ⟨-, hchk⟩ := verifyBytesZkSingleOf_singleCheck (hdec d) (hsys d) hacc
  have hpre' := preOk_of_singleCheckZkOf hma hchk
  exact ⟨⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
    (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
    (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩,
    fun hstmt => by
      have h := verifyBytesZkSingleOf_statementOk (hdec d) (hsys d) hacc hstmt
      exact h⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk` for hiding
keys generated from fixed traces, with lookup balance in the field and base-field tuples, charging
the squeeze queries.** The hypotheses and the bound of
`verifyBytesZkSingle_soundness_v6zk_keyed_field_sq`; the event is that an accepted single proof on
the generated key fails `OneShardStatementHoldsFieldFixedBaseZk` for `T`. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    fixedSingleTranscriptSimulationZkSq (fslots := 32) (slots := sys.fri.numQueries + 1) P k₀
      sys T hma hNp hfix1 le_rfl le_rfl s₀
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck
  have hsys := zkKeyWith_toSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  have hadvK := queryBound_keyedAdversaryZk k₀ sys T hadv
  let attempt : Digest × A → Digest × ZkSingleAttempt :=
    fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)
  let E : Digest × ZkSingleAttempt → Prop := fun a =>
    ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T a.2.preamble
  have hred : ∀ out l, Outcome (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv) attempt)
      [] out l →
      ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
          (output out.1.2).1 (output out.1.2).2 = true) ∧
        ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T
          (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble) →
      sys.fri = P.fri ∧ out.2 = true ∧ E (attempt out.1) := by
    intro out l hout ⟨⟨G, hG, hacc⟩, hbad⟩
    have hroot := root_of_keyedExperimentZk k₀ sys T hout G hG
    obtain ⟨hchk, hf⟩ :=
      fixedSingleCheckZkOf_of_verifyBytesZkSingleOf P k₀ sys T hdec hsys hroot hacc
    refine ⟨hf, ?_, hbad⟩
    rw [byteExperiment_accepts hv _ _ hout G hG]
    exact hchk
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l hout hE =>
      hf (hred out l hout hE).1).trans ?_
    rw [prob_false]
    exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)))
      (hybridLoss_nonneg 12 (NT + N) (NT + Q))
  have hfri : sys.fri = FriParams.ultraCompact400KBZk := hf.trans hfriP
  have hslots : 56 ≤ sys.fri.numQueries + 1 := by rw [hfri]; decide
  have htwo : sys.maxLogDegree + 5 ≤ 31 := ZkKey.maxLogDegree_add_five_le_of_toSystem hks hlb
  let cont : Digest × A → OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
      ((Digest × A) × Bool) := fun a =>
    experimentFixedZkSingle s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
      P.bounds.toBounds (.pure a) attempt
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_byteExperiment_le_hybridLoss S hv hfaith (keyedAdversaryZk k₀ sys T adv)
    hadvK attempt E (fun a => SingleCoveredZk P.bounds.toBounds a.2 ∧ E a)
    (fun G a h hE => by
      simp only [fixedSingleCheckZkOf, Bool.and_eq_true] at h
      exact ⟨singleCoveredZk_of_singleCheckZkOf h.2, hE⟩) cont hcont
  have hideal := soundness_fixedZkSingleBase_ultraCompact400KBZk_sq P.bounds.toBounds s₀ sys hfri
    k₀.hidingParams saltEmbed T fixedSaltsZk hplain hfixed hheightOk htwo
    (UnpinnedWalk.boundsLE_boundsMax sys P.bounds) hNp hB hG hC hZ hT le_rfl hslots (by norm_num)
    hcap (S.queryBound_adversary hv.queryBound hadvK attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadvK attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  have hexp : (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt).bind cont =
      experimentFixedZkSingle s₀ starkModel sys k₀.hidingParams saltEmbed hcap T fixedSaltsZk
        P.bounds.toBounds (S.adversary verifyM (keyedAdversaryZk k₀ sys T adv) attempt) attempt :=
    bind_experimentFixedZkSingle s₀ sys k₀.hidingParams hcap T _ _ attempt
  rw [hexp] at hmain
  refine (prob_mono_of_outcome fun out l hout hE => (hred out l hout hE).2).trans
    (hmain.trans ?_)
  refine add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal) le_rfl
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad⟩

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk` for hiding
keys generated from fixed traces, with lookup balance in the field and the sender bound.** The
hypotheses and the bound of `verifyBytesZkSingle_soundness_v6zk_keyed_field_sq`; the event is that
an accepted single proof on the generated key fails `OneShardStatementHoldsFieldLiftFixedZk` for
`T` at the bounds of the profile. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedZk starkModel sys T P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_field_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.lift (verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).1)

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk` for hiding
keys generated from fixed traces, with integer lookup balance.** The hypotheses of
`verifyBytesZkSingle_soundness_v6zk_keyed_field_sq`, the key check of integer balance of one shard
(`oneShardBalanceKeyOk`, on the system of the template) and a profile that checks the statement;
the event is that an accepted single proof on the generated key fails
`OneShardStatementHoldsIntFixedZk` for `T` at the bounds of the profile. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_int_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedZk starkModel sys T P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have := fp3Model_charP
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey
    ((verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).2 hstmt))

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk` for hiding
keys generated from fixed traces, with lookup balance in the field, the sender bound and
base-field tuples.** The hypotheses and the bound of
`verifyBytesZkSingle_soundness_v6zk_keyed_field_sq`; the event is that an accepted single proof on
the generated key fails `OneShardStatementHoldsFieldLiftFixedBaseZk` for `T` at the bounds of the
profile: the trace columns of the tuple are Goldilocks-valued (`TupleBaseZk`). -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_field_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldLiftFixedBaseZk starkModel sys T P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.lift (verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).1)

/-- **Random-oracle soundness of `Profile.verifyBytesZkSingle` at `ultraCompact400KBZk` for hiding
keys generated from fixed traces, with integer lookup balance and base-field tuples.** The
hypotheses of `verifyBytesZkSingle_soundness_v6zk_keyed_int_sq`; the event is that an accepted
single proof on the generated key fails `OneShardStatementHoldsIntFixedBaseZk` for `T` at the
bounds of the profile. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_keyed_int_base_sq {P : Profile} {k₀ : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.key.wireOk = true) (hrw : k₀.randomizerWidth < 65536)
    (hml : k₀.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k₀.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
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
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsIntFixedBaseZk starkModel sys T P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have := fp3Model_charP
  have hma := VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfriP
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytesZkSingle_soundness_v6zk_keyed_field_base_sq
    hw hrw hml hck hks hT hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output =>
    (prob_mono (fun out l hE => ⟨hE.1, fun hF => ?_⟩) _ _).trans (hbound A adv Q hadv output)⟩
  obtain ⟨⟨G, -, hacc⟩, hbad⟩ := hE
  exact hbad (hF.toInt hkey
    ((verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hacc).2 hstmt))

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed
