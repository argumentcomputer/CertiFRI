import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiField
import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast
import CryptixProofs.CertiFRI.P3.CompactOracle
import CryptixProofs.CertiFRI.P3.BatchRoundTrip

/-!
# Random-oracle soundness of the compact one-shard verifier

`Profile.verifyCompactBytes` (`Cryptix/CertiFRI/P3/Compact.lean`) decodes compact bytes and the claims,
forms the batch of one shard they describe with no messages (`oneShardBatch`), and runs
`Profile.verifyBytes` on its bincode encoding. Its soundness is that of the one-shard byte-level
theorems of `Profile.verifyBytes` (`P3/VerifyBytesUnpinnedMultiKeyed.lean`,
`P3/VerifyBytesUnpinnedMultiField.lean`, `P3/UnpinnedMultiFast.lean`), with the same experiment
and the same bound.

## The reduction

An adversary that outputs claims and compact bytes `(c, cb)` is, unchanged, an adversary that
outputs the claims `c`, no messages, and the bincode bytes
`(compactToBatchBytes (keyWith k₀ default) c cb).getD ByteArray.empty`: it makes the same oracle
queries, so it has the same query bound. Whenever the compact verifier accepts against an oracle
`G`, the batch verifier accepts those bytes against `G`: the key of the experiment is
`keyWith k₀ d`, whose compact layout does not depend on `d` (`keyWith_compactShape`), so the
bytes the compact verifier checks are exactly those bytes. The batch the batch verifier decodes
from them is the batch of one shard the compact bytes describe (`compactBatchOf`), by the round
trip of the batch encoder (`decodeBatch_compactToBatchBytes`). So the event of the compact
theorem implies the event of the batch theorem, in the same experiment (`compact_keyed_transfer`,
`compact_noFixed_transfer`).

The bytes Ix ships are verified under the single-proof transcript, which is a different protocol;
this verifier accepts compact proofs made under the batch transcript (multi-stark's
`prove_one_shard`).

## Main results

For each preset `ep1Balanced` (`FriParams.compact400KBBalanced`), `ep1UltraZk`
(`FriParams.ultraCompact400KBZk`, non-hiding) and `ep1Fast` (`compact400KBFast`):

* `verifyCompactBytes_soundness_<preset>_keyed`: keys generated from fixed traces `T`, statement
  `OneShardStatementHolds` (integer balance);
* `_keyed_field`, `_keyed_plain_field`: the same with `OneShardStatementHoldsField`,
  `OneShardStatementHoldsFieldPlain`;
* `_noFixed_field`, `_noFixed_plain_field`: keys without fixed traces.

With `N = byteBatchQueries q 1`, `N_T = fixedRootQueries`, `SQ = shardQueriesPrunedSponge`,
`c = 12`, `M₀ = (N_T + Q) + (N_T + N)` (`M₀ = Q + N` without fixed traces), every bound is
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`.
-/

namespace Cryptix.CertiFRI.P3.VerifyCompactBytes

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  VerifyBytesUnpinnedMultiKeyed

/-- The compact layout of a generated key does not depend on its commitment. -/
theorem keyWith_compactShape (k₀ : Key) (d d' : Digest) :
    (keyWith k₀ d).compactShape = (keyWith k₀ d').compactShape := rfl

theorem compactToBatchBytes_keyWith (k₀ : Key) (d : Digest) :
    compactToBatchBytes (keyWith k₀ d) = compactToBatchBytes (keyWith k₀ default) := by
  funext c cb
  unfold compactToBatchBytes
  rw [keyWith_compactShape k₀ d default]

theorem compactBatchOf_keyWith (k₀ : Key) (d : Digest) :
    compactBatchOf (keyWith k₀ d) = compactBatchOf (keyWith k₀ default) := by
  funext c cb
  unfold compactBatchOf
  rw [keyWith_compactShape k₀ d default]

/-- The bincode output of a compact adversary: its claims, no messages, and the bincode bytes of
the batch of one shard its compact bytes describe for `key`. -/
def batchOutput {A : Type} (key : Key) (output : A → ByteArray × ByteArray) (a : A) :
    ByteArray × ByteArray × ByteArray :=
  ((output a).1, encodeMessages #[],
    (compactToBatchBytes key (output a).1 (output a).2).getD ByteArray.empty)

theorem batchOf_batchOutput {A : Type} (key : Key) (output : A → ByteArray × ByteArray) (a : A) :
    batchOf (batchOutput key output a).2.2 = compactBatchOf key (output a).1 (output a).2 :=
  decodeBatch_compactToBatchBytes key _ _

/-- Acceptance of the compact verifier for a key `key` with the compact layout of `key'` is
acceptance of the batch verifier on the bincode output for `key'`. -/
theorem verifyBytesOf_batchOutput {A : Type} {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes : ByteArray} {key key' : Key} (hk : decodeKey vkBytes = some key)
    (hkey : compactToBatchBytes key = compactToBatchBytes key')
    (output : A → ByteArray × ByteArray) (a : A)
    (h : P.verifyCompactBytesOf G vkBytes (output a).1 (output a).2 = true) :
    P.verifyBytesOf G vkBytes (batchOutput key' output a).1 (batchOutput key' output a).2.1
      (batchOutput key' output a).2.2 = true := by
  obtain ⟨key'', bb, hk'', hb, hv⟩ := Profile.verifyCompactBytesOf_eq_true h
  rw [hk] at hk''
  cases hk''
  simp only [batchOutput, ← hkey, hb, Option.getD_some]
  exact hv

/-- **The transfer for generated keys.** A bound on the batch event of the one-shard theorems
for every bincode output gives the same bound on the compact event for every compact output, in
the same experiment. -/
theorem compact_keyed_transfer {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hw : k₀.WireOk) (hck : (keyWith k₀ default).check = true)
    {verifyM : Digest × Batch → OracleComp ByteAns Bool} {A : Type}
    {adv : ByteArray → OracleComp ByteAns A} (Bad : BatchPreamble Goldilocks Digest → Prop)
    {ε : ℝ}
    (h : ∀ output : A → ByteArray × ByteArray × ByteArray,
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
              (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
          Bad (batchOf (output out.1.2).2.2).preamble)
        (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
          fun p => (p.1, batchOf (output p.2).2.2)) [] ≤ ε)
    (output : A → ByteArray × ByteArray) :
    prob (fun out l =>
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
            (output out.1.2).2 = true) ∧
        Bad (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2).preamble)
      (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
        fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2)) [] ≤
      ε := by
  have hb := h (batchOutput (keyWith k₀ default) output)
  simp only [batchOf_batchOutput] at hb
  refine (prob_mono (fun out l hE => ?_) _ _).trans hb
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  exact ⟨⟨G, hG, verifyBytesOf_batchOutput (decodeKey_keyWith hw hck out.1.1)
    (compactToBatchBytes_keyWith k₀ out.1.1) output out.1.2 hacc⟩, hbad⟩

/-- **The transfer for a key given to the adversary.** -/
theorem compact_noFixed_transfer {P : Profile} {k : Key} (hk : decodeKey (encodeKey k) = some k)
    {verifyM : Batch → OracleComp ByteAns Bool} {A : Type}
    {adv : ByteArray → OracleComp ByteAns A} (Bad : BatchPreamble Goldilocks Digest → Prop)
    {ε : ℝ}
    (h : ∀ output : A → ByteArray × ByteArray × ByteArray,
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
              (output out.1).2.2 = true) ∧
          Bad (batchOf (output out.1).2.2).preamble)
        (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2) [] ≤ ε)
    (output : A → ByteArray × ByteArray) :
    prob (fun out l =>
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
        Bad (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
      (byteExperiment verifyM (adv (encodeKey k))
        fun a => compactBatchOf k (output a).1 (output a).2) [] ≤ ε := by
  have hb := h (batchOutput k output)
  simp only [batchOf_batchOutput] at hb
  refine (prob_mono (fun out l hE => ?_) _ _).trans hb
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  exact ⟨⟨G, hG, verifyBytesOf_batchOutput hk rfl output out.1 hacc⟩, hbad⟩

/-! ## `compact400KBBalanced` -/

/-- **Random-oracle soundness of `Profile.verifyCompactBytes` for keys generated from fixed traces,
at `FriParams.compact400KBBalanced`**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Balanced_keyed`; the
adversary outputs claims and compact bytes, and the event is that `verifyCompactBytesOf` accepts
the generated key with them, against an oracle agreeing with the final log, while the batch of one
shard they describe does not satisfy `OneShardStatementHolds` for `T`. -/
theorem verifyCompactBytes_soundness_ep1Balanced_keyed {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Balanced_keyed hw hck hks hT hshards1
    hfri hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHolds starkModel sys T P.bounds pre) (hb A adv Q hadv) output⟩

/-- **`verifyCompactBytes_soundness_ep1Balanced_keyed` with balance in the field**: the hypotheses
and the bound of `verifyBytes_oneShard_soundness_ep1Balanced_keyed_field`, statement
`OneShardStatementHoldsField`. -/
theorem verifyCompactBytes_soundness_ep1Balanced_keyed_field {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Balanced_keyed_field hw hck hks hT
    hshards1 hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsField starkModel sys T P.bounds pre) (hb A adv Q hadv) output⟩

/-- **`verifyCompactBytes_soundness_ep1Balanced_keyed_field` with plain constraints**: the
hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field`,
statement `OneShardStatementHoldsFieldPlain`. -/
theorem verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field hw hck hks
    hT hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds pre) (hb A adv Q hadv) output⟩

/-- **Random-oracle soundness of `Profile.verifyCompactBytes` for keys without fixed traces, at
`FriParams.compact400KBBalanced`**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field`;
the key `k` is given to the adversary, which outputs claims and compact bytes; the event is that
`verifyCompactBytesOf` accepts them while the batch of one shard they describe does not satisfy
`OneShardStatementHoldsField` for the empty fixed traces. -/
theorem verifyCompactBytes_soundness_ep1Balanced_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field hw hck hks hnf
    hshards1 hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds pre)
      (hb A adv Q hadv) output⟩

/-- **`verifyCompactBytes_soundness_ep1Balanced_noFixed_field` with plain constraints**: the
hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field`,
statement `OneShardStatementHoldsFieldPlain`. -/
theorem verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field hw hck hks
    hnf hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds pre)
      (hb A adv Q hadv) output⟩

/-! ## `ultraCompact400KBZk` (non-hiding) -/

/-- **Random-oracle soundness of `Profile.verifyCompactBytes` for keys generated from fixed traces,
at `FriParams.ultraCompact400KBZk`**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1UltraZk_keyed`; the
adversary outputs claims and compact bytes, and the event is that `verifyCompactBytesOf` accepts
the generated key with them, against an oracle agreeing with the final log, while the batch of one
shard they describe does not satisfy `OneShardStatementHolds` for `T`. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_keyed {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_keyed hw hck hks hT hshards1
    hfri hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHolds starkModel sys T P.bounds pre) (hb A adv Q hadv) output⟩

/-- **`verifyCompactBytes_soundness_ep1UltraZk_keyed` with balance in the field**: the hypotheses
and the bound of `verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field`, statement
`OneShardStatementHoldsField`. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_keyed_field {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field hw hck hks hT
    hshards1 hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsField starkModel sys T P.bounds pre) (hb A adv Q hadv) output⟩

/-- **`verifyCompactBytes_soundness_ep1UltraZk_keyed_field` with plain constraints**: the
hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field`,
statement `OneShardStatementHoldsFieldPlain`. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field hw hck hks
    hT hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds pre) (hb A adv Q hadv) output⟩

/-- **Random-oracle soundness of `Profile.verifyCompactBytes` for keys without fixed traces, at
`FriParams.ultraCompact400KBZk`**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field`;
the key `k` is given to the adversary, which outputs claims and compact bytes; the event is that
`verifyCompactBytesOf` accepts them while the batch of one shard they describe does not satisfy
`OneShardStatementHoldsField` for the empty fixed traces. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field hw hck hks hnf
    hshards1 hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds pre)
      (hb A adv Q hadv) output⟩

/-- **`verifyCompactBytes_soundness_ep1UltraZk_noFixed_field` with plain constraints**: the
hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field`,
statement `OneShardStatementHoldsFieldPlain`. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field hw hck hks
    hnf hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds pre)
      (hb A adv Q hadv) output⟩

/-! ## `compact400KBFast` -/

/-- **Random-oracle soundness of `Profile.verifyCompactBytes` for keys generated from fixed traces,
at `FriParams.compact400KBFast`**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Fast_keyed`; the
adversary outputs claims and compact bytes, and the event is that `verifyCompactBytesOf` accepts
the generated key with them, against an oracle agreeing with the final log, while the batch of one
shard they describe does not satisfy `OneShardStatementHolds` for `T`. -/
theorem verifyCompactBytes_soundness_ep1Fast_keyed {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Fast_keyed hw hck hks hT hshards1
    hfri hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHolds starkModel sys T P.bounds pre) (hb A adv Q hadv) output⟩

/-- **`verifyCompactBytes_soundness_ep1Fast_keyed` with balance in the field**: the hypotheses
and the bound of `verifyBytes_oneShard_soundness_ep1Fast_keyed_field`, statement
`OneShardStatementHoldsField`. -/
theorem verifyCompactBytes_soundness_ep1Fast_keyed_field {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Fast_keyed_field hw hck hks hT
    hshards1 hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsField starkModel sys T P.bounds pre) (hb A adv Q hadv) output⟩

/-- **`verifyCompactBytes_soundness_ep1Fast_keyed_field` with plain constraints**: the
hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field`,
statement `OneShardStatementHoldsFieldPlain`. -/
theorem verifyCompactBytes_soundness_ep1Fast_keyed_plain_field {P : Profile} {k₀ : Key}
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
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field hw hck hks
    hT hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds pre) (hb A adv Q hadv) output⟩

/-- **Random-oracle soundness of `Profile.verifyCompactBytes` for keys without fixed traces, at
`FriParams.compact400KBFast`**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Fast_noFixed_field`;
the key `k` is given to the adversary, which outputs claims and compact bytes; the event is that
`verifyCompactBytesOf` accepts them while the batch of one shard they describe does not satisfy
`OneShardStatementHoldsField` for the empty fixed traces. -/
theorem verifyCompactBytes_soundness_ep1Fast_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Fast_noFixed_field hw hck hks hnf
    hshards1 hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds pre)
      (hb A adv Q hadv) output⟩

/-- **`verifyCompactBytes_soundness_ep1Fast_noFixed_field` with plain constraints**: the
hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field`,
statement `OneShardStatementHoldsFieldPlain`. -/
theorem verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field hw hck hks
    hnf hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds pre)
      (hb A adv Q hadv) output⟩

end Cryptix.CertiFRI.P3.VerifyCompactBytes
