import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractSim
import CryptixProofs.CertiFRI.P3.SetupKeyed

/-!
# Simultaneous knowledge soundness after a setup, and the per-output form

The simultaneous theorems of `P3/VerifyBytesPinnedExtractSim.lean` hold for every byte-level
computation. Instantiated at a computation that runs a setup with at most `N_G` queries and then
an adversary with at most `Q` queries on its result (`afterSetup gen adv`), they charge
`N_G + Q` queries. The setups of the keyed theorems are the key generation for the fixed traces
`T` (`N_G = N_T`) and, for the second of two keys, the key generation for other fixed traces `T'`
followed by that for `T` (`N_G = N_T' + N_T`).

The per-output event of a keyed experiment (accepted output, invalid extracted witness) is an
instance of the event of the final log: the experiment runs the verifier on the output, so its
final log answers that verification (`logInvalidAccepted_of_byteExperiment`). As a computation
with at most `(N_T + Q) + (N_T + N)` queries, the experiment receives the simultaneous bound at
that count, which is the bound of the keyed theorem: the keyed theorem follows
(`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_sim`).

## Main results

* `verifyBytesPinned_knowledgeField_v6_569_sim_afterSetup_checked_unique_plain_field_base`:
  after any setup.
* `verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base` and its
  `_tight` form: after the key generation for `T`.
* `verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base` and its
  `_tight` form: after the key generation for `T'` and then for `T`.
* `logInvalidAccepted_of_byteExperiment`,
  `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_sim`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedExtractBase SetupKeyed TightBound
  TranscriptSim

/-! ## After a setup -/

/-- **Simultaneous knowledge soundness with base-field tables after a setup**: under the
hypotheses of `verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base`, for
every setup `gen` with at most `N_G` queries and every adversary with at most `Q` queries on the
setup's result, the bound of that theorem at `M₀ = N_G + Q`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_afterSetup_checked_unique_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (K : Type) (gen : OracleComp ByteAns K) (NG : ℕ), gen.QueryBound NG →
        ∀ (A : Type) (adv : K → OracleComp ByteAns A) (Q : ℕ), (∀ k, (adv k).QueryBound Q) →
          prob (fun _ l => LogInvalidAccepted P k₀ verifyM
              (fun l d pb =>
                ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
            (afterSetup gen adv) [] ≤
            ((5 * (NG + Q) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (NG + Q) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((NG + Q : ℕ) : ℝ) * ((NG + Q : ℕ) - 1) + (NG + Q : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (NG + Q) : ℕ) : ℝ) * (((c * (NG + Q) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base hw hck hks hT hma
      hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun K gen NG hg A adv Q hadv =>
    h _ (afterSetup gen adv) (NG + Q) (queryBound_afterSetup hg hadv)⟩

/-- **Simultaneous knowledge soundness with base-field tables after the key generation**: under
the hypotheses of the keyed theorem
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`, for every
adversary with at most `Q` queries that runs after the generation of the root `d` of `T` and reads
it (and with it the bytes `encodeKey (keyWith k₀ d)` of the key), the probability that the final
log contains an accepted verification, for any key of the family of `k₀`, of an attempt whose
extracted family is not `ExtractedFieldPlainBaseValidBytes` is at most
`(5 M₀ + SQ) / 2 ^ 128 + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ c M₀ (c M₀ + 1) / 2 ^ 257`, `M₀ = N_T + Q`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : Digest → OracleComp ByteAns A) (Q : ℕ), (∀ d, (adv d).QueryBound Q) →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          (afterSetup (keygenRoot sys T) adv) [] ≤
          ((5 * (NT + Q) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * (NT + Q) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((NT + Q : ℕ) : ℝ) * ((NT + Q : ℕ) - 1) + (NT + Q : ℕ)) / 2 ^ 256 +
              1 / 2 ^ 256 * ((c * (NT + Q) : ℕ) : ℝ) * (((c * (NT + Q) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_sim_afterSetup_checked_unique_plain_field_base hw hck
      hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv =>
    h _ (keygenRoot sys T) NT (queryBound_keygenRootComp .v6Batch sys T) A adv Q hadv⟩

/-- **Simultaneous knowledge soundness with base-field tables for the second of two generated
keys**: as `verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base`,
after the generation of the root of other fixed traces `T'` of a system `sys'` and then of the
root of `T`, for an adversary that reads both roots, at `M₀ = (N_T' + N_T) + Q`,
`N_T' = fixedRootQueries starkModel sys' T'`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest)
    (sys' : System Goldilocks Digest) (T' : FixedTrace Goldilocks) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let NT' := fixedRootQueries starkModel sys' T'
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
        (∀ k, (adv k).QueryBound Q) →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          (afterSetup (pairSetup (keygenRoot sys' T') (keygenRoot sys T)) adv) [] ≤
          ((5 * ((NT' + NT) + Q) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((c * ((NT' + NT) + Q) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            ((((NT' + NT) + Q : ℕ) : ℝ) * (((NT' + NT) + Q : ℕ) - 1) + ((NT' + NT) + Q : ℕ)) /
                2 ^ 256 +
              1 / 2 ^ 256 * ((c * ((NT' + NT) + Q) : ℕ) : ℝ) *
                (((c * ((NT' + NT) + Q) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT NT' SQ c
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_sim_afterSetup_checked_unique_plain_field_base hw hck
      hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q hadv =>
    h _ (pairSetup (keygenRoot sys' T') (keygenRoot sys T)) (NT' + NT)
      (queryBound_pairSetup (queryBound_keygenRootComp .v6Batch sys' T')
        (queryBound_keygenRootComp .v6Batch sys T)) A adv Q hadv⟩

/-! ## At the tight bound -/

/-- The transcript load of a setup with at most `N_G` queries followed by an adversary of
transcript load at most `W` is at most `N_G (S + 1) + W`. -/
theorem queryCost_afterSetup_load {K A : Type} {gen : OracleComp ByteAns K} {NG W S : ℕ}
    (hg : gen.QueryBound NG) {adv : K → OracleComp ByteAns A}
    (hW : ∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (S + 1)) W) :
    (afterSetup gen adv).QueryCost (transcriptLoad .v6Batch (S + 1)) (NG * (S + 1) + W) :=
  (hg.queryCost fun x => transcriptLoad_le .v6Batch (S + 1) x).bind fun k =>
    ((hW k).bind fun _ => queryCost_pure _ 0).mono (by rw [Nat.add_zero])

/-- **Simultaneous knowledge soundness with base-field tables after the key generation, at the
tight bound**: as `verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base`,
for an adversary with at most `Q` queries and transcript load at most `W` on every root, with
`c M₀` replaced by `M = N_T (S + 1) + W + 9 (N_T + Q)`, `M₀ = N_T + Q`:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + hybridLossCost M M₀`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : Digest → OracleComp ByteAns A) (Q W : ℕ),
        (∀ d, (adv d).QueryBound Q) →
        (∀ d, (adv d).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          (afterSetup (keygenRoot sys T) adv) [] ≤
          ((5 * (NT + Q) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * ((NT * (P.bounds.shards + 1) + W + (NT + Q) * 9 + SQ + NT : ℕ) : ℝ) ^ 2 /
              2 ^ 257 +
            hybridLossCost (NT * (P.bounds.shards + 1) + W + (NT + Q) * 9) (NT + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight hw hck hks hT
      hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hW =>
    h _ (afterSetup (keygenRoot sys T) adv) (NT + Q) _
      (queryBound_afterSetup (queryBound_keygenRootComp .v6Batch sys T) hadv)
      (queryCost_afterSetup_load (queryBound_keygenRootComp .v6Batch sys T) hW)⟩

/-- `verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tight`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tightWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
   
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest)
    (sys' : System Goldilocks Digest) (T' : FixedTrace Goldilocks) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let NT' := fixedRootQueries starkModel sys' T'
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q W : ℕ),
        (∀ k, (adv k).QueryBound Q) →
        (∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        prob (fun _ l => LogInvalidAcceptedWith qlog P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          (afterSetup (pairSetup (keygenRoot sys' T') (keygenRoot sys T)) adv) [] ≤
          ((5 * ((NT' + NT) + Q) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * (((NT' + NT) * (P.bounds.shards + 1) + W + ((NT' + NT) + Q) * 9 + SQ + NT : ℕ) :
              ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost ((NT' + NT) * (P.bounds.shards + 1) + W + ((NT' + NT) + Q) * 9)
              ((NT' + NT) + Q) := by
  intro N NT NT' SQ
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tightWith (qlog := qlog) hw hck hks hT
      hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  have hg := queryBound_pairSetup (queryBound_keygenRootComp .v6Batch sys' T')
    (queryBound_keygenRootComp .v6Batch sys T)
  exact ⟨verifyM, hv, fun A adv Q W hadv hW =>
    h _ (afterSetup (pairSetup (keygenRoot sys' T') (keygenRoot sys T)) adv) ((NT' + NT) + Q) _
      (queryBound_afterSetup hg hadv) (queryCost_afterSetup_load hg hW)⟩

/-- **Simultaneous knowledge soundness with base-field tables for the second of two generated
keys, at the tight bound**: as
`verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base`, for an
adversary with at most `Q` queries and transcript load at most `W` on every pair of roots, with
`M₀ = (N_T' + N_T) + Q` and `M = (N_T' + N_T)(S + 1) + W + 9 M₀`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest)
    (sys' : System Goldilocks Digest) (T' : FixedTrace Goldilocks) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let NT' := fixedRootQueries starkModel sys' T'
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q W : ℕ),
        (∀ k, (adv k).QueryBound Q) →
        (∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          (afterSetup (pairSetup (keygenRoot sys' T') (keygenRoot sys T)) adv) [] ≤
          ((5 * ((NT' + NT) + Q) + SQ : ℕ) : ℝ) / 2 ^ 128 +
            3 * (((NT' + NT) * (P.bounds.shards + 1) + W + ((NT' + NT) + Q) * 9 + SQ + NT : ℕ) :
              ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost ((NT' + NT) * (P.bounds.shards + 1) + W + ((NT' + NT) + Q) * 9)
              ((NT' + NT) + Q) :=
  verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tightWith (qlog := Stark.quotientLog)
    (hw := hw) (hck := hck) (hks := hks) (hT := hT) (hma := hma) (hbl := hbl) (hqn := hqn)
    (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hplainC := hplainC) (s₀ := s₀) (sys' := sys') (T' := T') ..

/-! ## The per-output form -/

/-- **The per-output event of a keyed experiment is an event of its final log.** If the
experiment of `verifyM` on the attempt of an adversary whose runs determine the commitment
(`RootsTo`) ends with a log on which the pinned byte-level verifier accepts the adversary's
statement for the key of the commitment while `Valid` fails, the final log contains an accepted
verification of that attempt: `LogInvalidAccepted`. -/
theorem logInvalidAccepted_of_byteExperiment {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool} {Nv : ℕ}
    (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) Nv verifyM)
    {Valid : Log ByteAns → Digest → PinnedBatch → Prop}
    {K A : Type} {key : K → Digest} {B : OracleComp ByteAns (K × A)} (hB : RootsTo sys T key B)
    {stmt : A → ByteArray × ByteArray × ByteArray} {out : (K × A) × Bool} {l : Log ByteAns}
    (hout : Outcome (byteExperiment verifyM B fun p => (key p.1, pinnedBatchOf (stmt p.2).2.2))
      [] out l)
    (hacc : ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ (key out.1.1))) (stmt out.1.2).1
        (stmt out.1.2).2.1 (stmt out.1.2).2.2 = true)
    (hbad : ¬ Valid l (key out.1.1) (pinnedBatchOf (stmt out.1.2).2.2)) :
    LogInvalidAccepted P k₀ verifyM Valid l := by
  obtain ⟨G, hG, hG'⟩ := hacc
  have hver := byteExperiment_verify_outcome hout
  have hchk := (fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
    (rootIs_of_byteExperiment hB hout G hG) hG').1
  rw [← byteExperiment_accepts hv _ _ hout G hG] at hchk
  rw [hchk] at hver
  exact ⟨key out.1.1, stmt out.1.2, hver, ⟨G, hG, hG'⟩, hbad⟩

/-- **The keyed theorem from the simultaneous one**: the statement of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`, with the same
bound, from `verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base` applied
to the keyed experiment as a computation with `(N_T + Q) + (N_T + N)` queries. -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_sim
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    type_of% (verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base hw hck
      hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀) := by
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base hw hck hks hT hma
      hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  refine (prob_mono_of_outcome (E' := fun _ l => LogInvalidAccepted P k₀ verifyM
      (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
    fun out l hout ⟨hacc, hbad⟩ => logInvalidAccepted_of_byteExperiment hdec hsys hv
      (rootsTo_keyedAdversary k₀ adv) (stmt := output) hout hacc hbad).trans ?_
  exact h _ _ _ (queryBound_byteExperiment hv.queryBound (queryBound_keyedAdversary k₀ sys T hadv)
    fun p => (p.1, pinnedBatchOf (output p.2).2.2))

end Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim
