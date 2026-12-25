import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleKeyed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3SingleMulti
import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast

/-!
# Random-oracle soundness of the compact single-proof verifier at the `EP1` presets

`Profile.verifyCompactSingleBytes`, the verifier of the compact single proofs Ix ships
(`System::verify_multiple_claims`, transcript domain `multi-stark/v6/transcript/single`), with
keyed BLAKE3 answered by a random oracle (`Profile.verifyCompactSingleBytesOf`), at the three
8-ary presets `compact400KBBalanced` (`L = 8`), `ultraCompact400KBZk` (`L = 10`; the verifier
rejects hiding profiles, so the statement is about the ordinary proof shape) and
`compact400KBFast` (`L = 8`). The hypotheses, events and bounds are those of the one-shard batch
theorems (`P3/VerifyBytesUnpinnedMultiKeyed.lean`, `P3/UnpinnedMultiFast.lean`,
`P3/VerifyBytesUnpinnedMultiField.lean`), with the adversary outputting claims and a compact
proof, decoded by `compactSingleOf` with the compact layout of the key.

## Main results

For each preset `ep1Balanced`, `ep1UltraZk`, `ep1Fast`:

* `verifyCompactSingleBytes_soundness_<preset>_keyed`: keys generated from fixed traces `T`, the
  event `¬ OneShardStatementHolds` for `T`, with the integer-balance check of the key and the
  statement checks of the profile;
* `_keyed_field`, `_keyed_plain_field`: the events `¬ OneShardStatementHoldsField` and
  `¬ OneShardStatementHoldsFieldPlain` for `T`;
* `_noFixed_field`, `_noFixed_plain_field`: keys without preprocessed indices, given to the
  adversary, the same events for the empty fixed traces.

With `N = byteBatchQueries q 1`, `N_T = fixedRootQueries` (`0` without fixed traces),
`SQ = shardQueriesPrunedSponge`, `c = 12`, `M₀ = (N_T + Q) + (N_T + N)`, the bound is
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesCompactSingle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed

/-! ## `FriParams.compact400KBBalanced` -/

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, at the `EP1` preset `FriParams.compact400KBBalanced`** (`logBlowup 4`, `58` queries, query proof of work `28`, arity up to `8`).

The key template `k₀` fits the wire format (`Key.wireOk`), passes the checks of a key with one
commitment root, and describes a system `sys` without stage-1 pinning passing the checks of an
admissible key, the numeric check at `L = 8`, the integer-balance check of one shard and
traces of height at most `2 ^ 27` (`Key.toSystem_maxLogDegree`); `T` passes the shape check of
fixed traces; the profile has one shard and the statement checks on. For every byte-level
adversary that makes at most `Q` queries on the bytes of every key, outputting claims and a
compact single proof: in the experiment that generates the key from `T` by oracle queries, runs
the adversary on its bytes and then the byte-level check, the probability that
`verifyCompactSingleBytesOf` accepts the generated key with the adversary's output, against an
oracle agreeing with the final log, while the preamble of the decoded attempt does not satisfy
`OneShardStatementHolds` for `T`, is at most
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`, `N = byteBatchQueries q 1`,
`M₀ = (N_T + Q) + (N_T + N)`, `c = 12`. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_keyed_of_ideal (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) hnum hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMulti_compact400KBBalanced_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hkey hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with lookup balance in the field, at `FriParams.compact400KBBalanced`** (`logBlowup 4`, `58` queries, query proof of work `28`, arity up to `8`). As
`verifyCompactSingleBytes_soundness_ep1Balanced_keyed`, with no integer-balance check of the key and no
statement check of the profile; the event is that the preamble of the decoded attempt does not
satisfy `OneShardStatementHoldsField` for `T`. Same bound. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_keyed_field_of_ideal (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMultiField_compact400KBBalanced_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBBalanced`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the event of
`verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field` with `OneShardStatementHoldsFieldPlain`.
Same bound. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field hw hck
    hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyCompactSingleBytesOf (multiArity_of_compact400KBBalanced hfri) hdec hsys
          hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with lookup balance in the field, at `FriParams.compact400KBBalanced`** (`logBlowup 4`, `58` queries, query proof of work `28`, arity up to `8`). The key `k` fits
the wire format, passes the checks of a key, and describes a system `sys` without preprocessed
indices passing `System.admissible`, the numeric check at `L = 8` (traces of at most `2 ^ 27`
rows); the profile has one shard. The event is that `verifyCompactSingleBytesOf` accepts `k`,
given to the adversary, with the adversary's claims and compact proof while the preamble of the
decoded attempt does not satisfy `OneShardStatementHoldsField` for the empty fixed traces. With
`N = byteBatchQueries q 1`, `SQ = shardQueriesPrunedSponge`, `c = 12`, the bound is
`(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_noFixed_field_of_ideal hw hck hks hshards1
    (multiArity_of_compact400KBBalanced hfri) (by rw [hfri]; decide)
    (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleNoFixedField_compact400KBBalanced_checked_sq s₀ sys P.bounds (hf.trans hfri) hadm
        hnf hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBBalanced`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
event of `verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field` with
`OneShardStatementHoldsFieldPlain`. Same bound. -/
theorem verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field hw
    hck hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheck hdec hks hacc
  exact OneShardStatementHoldsField.plain hS hplainC hT
    (heights_of_singleCheckOf (multiArity_of_compact400KBBalanced hfri) hchk)

/-! ## `FriParams.ultraCompact400KBZk` -/

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, at the `EP1` preset `FriParams.ultraCompact400KBZk`** (`logBlowup 4`, `55` queries, query proof of work `30`, arity up to `8`).

The key template `k₀` fits the wire format (`Key.wireOk`), passes the checks of a key with one
commitment root, and describes a system `sys` without stage-1 pinning passing the checks of an
admissible key, the numeric check at `L = 10`, the integer-balance check of one shard and
traces of height at most `2 ^ 27` (`Key.toSystem_maxLogDegree`); `T` passes the shape check of
fixed traces; the profile has one shard and the statement checks on. For every byte-level
adversary that makes at most `Q` queries on the bytes of every key, outputting claims and a
compact single proof: in the experiment that generates the key from `T` by oracle queries, runs
the adversary on its bytes and then the byte-level check, the probability that
`verifyCompactSingleBytesOf` accepts the generated key with the adversary's output, against an
oracle agreeing with the final log, while the preamble of the decoded attempt does not satisfy
`OneShardStatementHolds` for `T`, is at most
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`, `N = byteBatchQueries q 1`,
`M₀ = (N_T + Q) + (N_T + N)`, `c = 12`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_keyed_of_ideal (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) hnum hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMulti_ultraCompact400KBZk_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hkey hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with lookup balance in the field, at `FriParams.ultraCompact400KBZk`** (`logBlowup 4`, `55` queries, query proof of work `30`, arity up to `8`). As
`verifyCompactSingleBytes_soundness_ep1UltraZk_keyed`, with no integer-balance check of the key and no
statement check of the profile; the event is that the preamble of the decoded attempt does not
satisfy `OneShardStatementHoldsField` for `T`. Same bound. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_keyed_field_of_ideal (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMultiField_ultraCompact400KBZk_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.ultraCompact400KBZk`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the event of
`verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field` with `OneShardStatementHoldsFieldPlain`.
Same bound. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field hw hck
    hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyCompactSingleBytesOf (multiArity_of_ultraCompact400KBZk hfri) hdec hsys
          hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with lookup balance in the field, at `FriParams.ultraCompact400KBZk`** (`logBlowup 4`, `55` queries, query proof of work `30`, arity up to `8`). The key `k` fits
the wire format, passes the checks of a key, and describes a system `sys` without preprocessed
indices passing `System.admissible`, the numeric check at `L = 10` (traces of at most `2 ^ 27`
rows); the profile has one shard. The event is that `verifyCompactSingleBytesOf` accepts `k`,
given to the adversary, with the adversary's claims and compact proof while the preamble of the
decoded attempt does not satisfy `OneShardStatementHoldsField` for the empty fixed traces. With
`N = byteBatchQueries q 1`, `SQ = shardQueriesPrunedSponge`, `c = 12`, the bound is
`(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_noFixed_field_of_ideal hw hck hks hshards1
    (multiArity_of_ultraCompact400KBZk hfri) (by rw [hfri]; decide)
    (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleNoFixedField_ultraCompact400KBZk_checked_sq s₀ sys P.bounds (hf.trans hfri) hadm
        hnf hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.ultraCompact400KBZk`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
event of `verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field` with
`OneShardStatementHoldsFieldPlain`. Same bound. -/
theorem verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field hw
    hck hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheck hdec hks hacc
  exact OneShardStatementHoldsField.plain hS hplainC hT
    (heights_of_singleCheckOf (multiArity_of_ultraCompact400KBZk hfri) hchk)

/-! ## `FriParams.compact400KBFast` -/

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, at the `EP1` preset `FriParams.compact400KBFast`** (`logBlowup 4`, `62` queries, query proof of work `24`, arity up to `8`).

The key template `k₀` fits the wire format (`Key.wireOk`), passes the checks of a key with one
commitment root, and describes a system `sys` without stage-1 pinning passing the checks of an
admissible key, the numeric check at `L = 8`, the integer-balance check of one shard and
traces of height at most `2 ^ 27` (`Key.toSystem_maxLogDegree`); `T` passes the shape check of
fixed traces; the profile has one shard and the statement checks on. For every byte-level
adversary that makes at most `Q` queries on the bytes of every key, outputting claims and a
compact single proof: in the experiment that generates the key from `T` by oracle queries, runs
the adversary on its bytes and then the byte-level check, the probability that
`verifyCompactSingleBytesOf` accepts the generated key with the adversary's output, against an
oracle agreeing with the final log, while the preamble of the decoded attempt does not satisfy
`OneShardStatementHolds` for `T`, is at most
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`, `N = byteBatchQueries q 1`,
`M₀ = (N_T + Q) + (N_T + N)`, `c = 12`. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_keyed_of_ideal (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) hnum hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMulti_compact400KBFast_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hkey hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with lookup balance in the field, at `FriParams.compact400KBFast`** (`logBlowup 4`, `62` queries, query proof of work `24`, arity up to `8`). As
`verifyCompactSingleBytes_soundness_ep1Fast_keyed`, with no integer-balance check of the key and no
statement check of the profile; the event is that the preamble of the decoded attempt does not
satisfy `OneShardStatementHoldsField` for `T`. Same bound. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_keyed_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_keyed_field_of_ideal (Key.wireOk_spec hw) hck hks hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleTensorFixedMultiField_compact400KBFast_checked_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys generated from fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBFast`**, for a template key whose constraints pass
`Admissible.constraintsPlainOk`: the event of
`verifyCompactSingleBytes_soundness_ep1Fast_keyed_field` with `OneShardStatementHoldsFieldPlain`.
Same bound. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k₀ out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactSingleOf (keyWith k₀ default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k₀ default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyCompactSingleBytes_soundness_ep1Fast_keyed_field hw hck
    hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hS => hE.2 (hE.1.elim fun _ hG =>
      OneShardStatementHoldsField.plain hS hplainC hT
        (heights_of_verifyCompactSingleBytesOf (multiArity_of_compact400KBFast hfri) hdec hsys
          hG.2))⟩)
      _ _).trans (hbound A adv Q hadv output)⟩

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with lookup balance in the field, at `FriParams.compact400KBFast`** (`logBlowup 4`, `62` queries, query proof of work `24`, arity up to `8`). The key `k` fits
the wire format, passes the checks of a key, and describes a system `sys` without preprocessed
indices passing `System.admissible`, the numeric check at `L = 8` (traces of at most `2 ^ 27`
rows); the profile has one shard. The event is that `verifyCompactSingleBytesOf` accepts `k`,
given to the adversary, with the adversary's claims and compact proof while the preamble of the
decoded attempt does not satisfy `OneShardStatementHoldsField` for the empty fixed traces. With
`N = byteBatchQueries q 1`, `SQ = shardQueriesPrunedSponge`, `c = 12`, the bound is
`(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 :=
  verifyCompactSingleBytes_noFixed_field_of_ideal hw hck hks hshards1
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide)
    (Admissible.numericOk_sound hnum).2.2.2.2.2 s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      soundness_singleNoFixedField_compact400KBFast_checked_sq s₀ sys P.bounds (hf.trans hfri) hadm
        hnf hnum hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _)
        le_rfl (by norm_num) hadv hadvS attempt

/-- **Random-oracle soundness of `Profile.verifyCompactSingleBytes` for keys without fixed
traces, with every constraint enforced on every row and lookup balance in the field, at
`FriParams.compact400KBFast`**, for a key whose constraints pass `Admissible.constraintsPlainOk`: the
event of `verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field` with
`OneShardStatementHoldsFieldPlain`. Same bound. -/
theorem verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field hw
    hck hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheck hdec hks hacc
  exact OneShardStatementHoldsField.plain hS hplainC hT
    (heights_of_singleCheckOf (multiArity_of_compact400KBFast hfri) hchk)

end Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
