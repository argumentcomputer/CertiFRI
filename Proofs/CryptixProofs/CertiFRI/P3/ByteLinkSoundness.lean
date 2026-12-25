import CryptixProofs.CertiFRI.P3.ByteLink
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Ud160
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonLookups
import CryptixProofs.CertiFRI.P3.VerifyBytesCovered

/-!
# Byte-level soundness from the link

The obligations `ByteLinkObligation` and `ByteLinkObligationMultiArity`
(`P3/ByteLink.lean`) reduce the byte-level experiment, in which keyed BLAKE3 is
a random oracle `G` on keyed inputs, to the field-level ideal experiment, up to
an additive `ε`. This file composes them with the field-level soundness
theorems. Every statement here is an implication from an obligation; the
obligations are not proved.

## The event

A field-level theorem bounds the event that the ideal verifier accepts an
attempt within the bounds that is bad for the rows committed in the final log
(`Bad l f a`). The byte-level event is that the byte-level verifier accepts an
attempt within the bounds that is bad for every log and every oracle
(`∀ l f, Bad l f a`): a property of the attempt alone, such as a statement
without any witness, which is what the obligation transfers.

## The statements

With `N(Q) = Q' Q + B.shards * shardQueriesPrunedSponge sys B 32` the query
count of the ideal experiment of the reduced adversary, the byte-level error
is the field-level error at `N(Q)` plus `ε Q`:

* `byteSoundness_ud160_digest32`, `byteSoundness_lookups_ud160_digest32`
  (`(lb 2, q ≥ 160, pow 20)`, unique decoding):
  `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 · 2 ^ 256) + ε Q`;
* `byteSoundnessJ_v6_569`, `byteSoundnessJ_v6_71` (Johnson regime, binary):
  the same form;
* `byteSoundnessJ_compact400KBBalanced`, `byteSoundnessJ_ultraCompact400KBZk`
  (Johnson regime, multi-arity) and `byteSoundnessJBL_compact400KBBalanced`,
  `byteSoundnessJBL_ultraCompact400KBZk` (one witness for constraints and
  lookup balance): the same form, from `ByteLinkObligationMultiArity`.

## `Profile.verifyBytes`

`Profile.verifyBytesOf P G` is `Profile.verifyBytes` with keyed BLAKE3
answered by `G`; at `G = keyedDigest` it is `Profile.verifyBytes`
(`Profile.verifyBytesOf_keyedDigest`). `verifyBytes_soundness_of_link` and its
multi-arity counterpart bound the probability that an adversary in the
byte-level experiment outputs claims, messages and a proof that
`verifyBytesOf P G` accepts for an oracle `G` consistent with the final log, while the decoded
batch is bad. That is the random-oracle statement for `verifyBytes`: it is
about a uniformly random `G`. Nothing is proved about keyed BLAKE3 itself;
applying the statement to the deployed verifier is the assumption that keyed
BLAKE3 at the `v6` batch keys behaves as such a `G` (the random-oracle model).
-/

namespace Cryptix.CertiFRI.P3.ByteLinkSoundness

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3.Wire
open Encoding ByteOracle ByteQueries ByteLink GoldilocksExt3

/-- The answers of the field-level oracle over `GoldilocksExt3` with 32-byte
digests. -/
abbrev IAns (fslots slots width : ℕ) :=
  STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width

/-- The attempts. -/
abbrev Att := BAttemptPruned Goldilocks GoldilocksExt3 Digest

/-! ## Composition, binary verifier -/

section Binary

variable {sep : DomainSep} {init : ChallengerState} {s₀ : Digest}
  {sys : System Goldilocks Digest} {B : Bounds} {fslots slots width : ℕ} {Q' : ℕ → ℕ}
  {ε : ℕ → ℝ}

/-- **Composition with a field-level bound.** If the link holds and every
field-level adversary with at most `Q` queries makes the ideal verifier accept
a covered attempt that is bad for the final log with probability at most
`bound Q`, then the byte-level verifier accepts a covered attempt that is bad
for every log with probability at most `bound (Q' Q) + ε Q`. -/
theorem byteSoundness_of_link
    (hlink : ByteLinkObligation sep init s₀ sys B fslots slots width Q' ε)
    (Bad : Log (IAns fslots slots width) → (∀ x, IAns fslots slots width x) → Att → Prop)
    (bound : ℕ → ℝ)
    (hideal : ∀ (A : Type) (adv' : OracleComp (IAns fslots slots width) A) (Q : ℕ),
      adv'.QueryBound Q → ∀ attempt : A → Att,
        prob (fun out l => ∃ f : ∀ x, IAns fslots slots width x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
              BatchCoveredPruned B (attempt out.1) ∧ Bad l f (attempt out.1))
          (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B adv' attempt) [] ≤
          bound Q) :
    ∃ verifyM, ComputesByteVerifier (fun G a => verifyBatchBoundedOf B.shards sep G init sys a)
        (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ attempt : A → Att,
          prob (fun out _ => out.2 = true ∧ BatchCoveredPruned B (attempt out.1) ∧
              ∀ l f, Bad l f (attempt out.1))
            (byteExperiment verifyM adv attempt) [] ≤ bound (Q' Q) + ε Q := by
  obtain ⟨verifyM, hv, hred⟩ := hlink
  refine ⟨verifyM, hv, fun A adv Q hadv attempt => ?_⟩
  obtain ⟨adv', hq, hle⟩ := hred A adv Q hadv attempt
    (fun a => BatchCoveredPruned B a ∧ ∀ l f, Bad l f a)
  refine hle.trans (add_le_add ((prob_mono ?_ _ _).trans (hideal A adv' (Q' Q) hq attempt)) le_rfl)
  rintro out l ⟨⟨f, hf, hacc⟩, hcov, hbad⟩
  exact ⟨f, hf, hacc, hcov, hbad l f⟩

/-- The field-level error of the 128-bit theorems at `N` queries with 32-byte
digests. -/
noncomputable def err128 (N : ℕ) : ℝ :=
  (N : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) + 3 * (N : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 256)

/-- **Byte-level unique-decoding constraint soundness at `(lb 2, q ≥ 160, pow 20)`**,
from the link: error `err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q`. -/
theorem byteSoundness_ud160_digest32
    (hlink : ByteLinkObligation sep init s₀ sys B fslots slots width Q' ε)
    (hbl : sys.fri.logBlowup = 2) (hqn : 160 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32)
    (hI : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hL : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (constraintBound sys 3 - 1) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hW : maxWidthBound sys 3 ≤ 2 ^ 32) (hO : maxOpeningsBound sys ≤ 2 ^ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) :
    ∃ verifyM, ComputesByteVerifier (fun G a => verifyBatchBoundedOf B.shards sep G init sys a)
        (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ attempt : A → Att,
          prob (fun out _ => out.2 = true ∧ BatchCoveredPruned B (attempt out.1) ∧
              ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
                BatchViolatesTensorPrunedSponge s₀ starkModel sys (1 - 3071 / 8192) l f
                (attempt out.1))
            (byteExperiment verifyM adv attempt) [] ≤
            err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q :=
  byteSoundness_of_link hlink _ (fun Q => err128 (Q + B.shards * shardQueriesPrunedSponge sys B 32))
    fun _ _ _ hadv attempt => by
      have := soundness_verifyBatchTensorPrunedSponge_ud160_digest32 B s₀ sys hbl hqn hqpow hfixed
        hheightOk hN hNp htwo hI hL hC hZ hW hO hfslots hslots hcommit hquery hwidth hadv attempt
      exact this

/-- **Byte-level unique-decoding lookup balance at `(lb 2, q ≥ 160, pow 20)`**, from
the link: error `err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q`. -/
theorem byteSoundness_lookups_ud160_digest32
    (hlink : ByteLinkObligation sep init s₀ sys B fslots slots width Q' ε)
    (hbl : sys.fri.logBlowup = 2) (hqn : 160 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32)
    (hI : 4 * 2 ^ 128 * (2 * itemBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hL : 4 * 2 ^ 128 * (2 * itemBound sys B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (constraintBound sys 3 - 1) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hW : maxWidthBound sys 3 ≤ 2 ^ 32) (hO : maxOpeningsBound sys ≤ 2 ^ 32)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) :
    ∃ verifyM, ComputesByteVerifier (fun G a => verifyBatchBoundedOf B.shards sep G init sys a)
        (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ attempt : A → Att,
          prob (fun out _ => out.2 = true ∧ BatchCoveredPruned B (attempt out.1) ∧
              ∀ (l : Log (IAns fslots slots width)) (_ : ∀ x, IAns fslots slots width x),
                ¬ BatchLookupsBalancedTensorPrunedSponge starkModel sys (1 - 3071 / 8192) B l
                  (attempt out.1))
            (byteExperiment verifyM adv attempt) [] ≤
            err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q :=
  byteSoundness_of_link hlink
    (fun l _ a => ¬ BatchLookupsBalancedTensorPrunedSponge starkModel sys (1 - 3071 / 8192) B l a)
    (fun Q => err128 (Q + B.shards * shardQueriesPrunedSponge sys B 32))
    fun _ _ _ hadv attempt => by
      have := soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest32 B s₀ sys hbl hqn hqpow
        hplain hfixed hheightOk hN hNp htwo hI hL hC hZ hW hO hfslots hslots hcommit hquery hwidth
        hadv attempt
      exact this

/-- **Byte-level Johnson-regime `v6` constraint soundness (`θ = 569 / 1024`, `L = 5`)**,
from the link: error `err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q`. -/
theorem byteSoundnessJ_v6_569
    (hlink : ByteLinkObligation sep init s₀ sys B fslots slots width Q' ε)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) :
    ∃ verifyM, ComputesByteVerifier (fun G a => verifyBatchBoundedOf B.shards sep G init sys a)
        (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ attempt : A → Att,
          prob (fun out _ => out.2 = true ∧ BatchCoveredPruned B (attempt out.1) ∧
              ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
                BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f
                (attempt out.1))
            (byteExperiment verifyM adv attempt) [] ≤
            err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q :=
  byteSoundness_of_link hlink _ (fun Q => err128 (Q + B.shards * shardQueriesPrunedSponge sys B 32))
    fun _ _ _ hadv attempt => by
      have := soundness_verifyBatchTensorPrunedSpongeJ_v6_569 B s₀ sys hbl hqn hqpow hfixed
        hheightOk hN hNp hC hZ hfslots hslots hcommit hquery hwidth hadv attempt
      rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at this

/-- **Byte-level Johnson-regime `v6` constraint soundness (`θ = 71 / 128`, `L = 5`)**,
from the link: error `err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q`. -/
theorem byteSoundnessJ_v6_71
    (hlink : ByteLinkObligation sep init s₀ sys B fslots slots width Q' ε)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (5 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (5 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) :
    ∃ verifyM, ComputesByteVerifier (fun G a => verifyBatchBoundedOf B.shards sep G init sys a)
        (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ attempt : A → Att,
          prob (fun out _ => out.2 = true ∧ BatchCoveredPruned B (attempt out.1) ∧
              ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
                BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (71 / 128) l f
                (attempt out.1))
            (byteExperiment verifyM adv attempt) [] ≤
            err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q :=
  byteSoundness_of_link hlink _ (fun Q => err128 (Q + B.shards * shardQueriesPrunedSponge sys B 32))
    fun _ _ _ hadv attempt => by
      have := soundness_verifyBatchTensorPrunedSpongeJ_v6_71 B s₀ sys hbl hqn hqpow hfixed
        hheightOk hN hNp hC hZ hfslots hslots hcommit hquery hwidth hadv attempt
      rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at this

end Binary

/-! ## Composition, multi-arity verifier -/

section MultiArity

variable {sep : DomainSep} {init : ChallengerState} {s₀ : Digest}
  {sys : System Goldilocks Digest} {hcap : 0 < sys.fri.maxLogArity} {B : Bounds}
  {fslots slots width : ℕ} {Q' : ℕ → ℕ} {ε : ℕ → ℝ}

/-- **Composition with a field-level bound, multi-arity verifier.** -/
theorem byteSoundnessMultiArity_of_link
    (hlink : ByteLinkObligationMultiArity sep init s₀ sys hcap B fslots slots width Q' ε)
    (Bad : Log (IAns fslots slots width) → (∀ x, IAns fslots slots width x) → Att → Prop)
    (bound : ℕ → ℝ)
    (hideal : ∀ (A : Type) (adv' : OracleComp (IAns fslots slots width) A) (Q : ℕ),
      adv'.QueryBound Q → ∀ attempt : A → Att,
        prob (fun out l => ∃ f : ∀ x, IAns fslots slots width x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
              BatchCoveredPruned B (attempt out.1) ∧ Bad l f (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv' attempt) [] ≤
          bound Q) :
    ∃ verifyM, ComputesByteVerifier
        (fun G a => verifyBatchMultiArityBoundedOf B.shards sep G init sys a)
        (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ attempt : A → Att,
          prob (fun out _ => out.2 = true ∧ BatchCoveredPruned B (attempt out.1) ∧
              ∀ l f, Bad l f (attempt out.1))
            (byteExperiment verifyM adv attempt) [] ≤ bound (Q' Q) + ε Q := by
  obtain ⟨verifyM, hv, hred⟩ := hlink
  refine ⟨verifyM, hv, fun A adv Q hadv attempt => ?_⟩
  obtain ⟨adv', hq, hle⟩ := hred A adv Q hadv attempt
    (fun a => BatchCoveredPruned B a ∧ ∀ l f, Bad l f a)
  refine hle.trans (add_le_add ((prob_mono ?_ _ _).trans (hideal A adv' (Q' Q) hq attempt)) le_rfl)
  rintro out l ⟨⟨f, hf, hacc⟩, hcov, hbad⟩
  exact ⟨f, hf, hacc, hcov, hbad l f⟩

/-- **Byte-level Johnson-regime `EP1` constraint soundness for
`FriParams.compact400KBBalanced` (`θ = 77 / 256`, `L = 8`)**, from the link:
error `err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q`. -/
theorem byteSoundnessJ_compact400KBBalanced
    (hlink : ByteLinkObligationMultiArity sep init s₀ sys hcap B fslots slots width Q' ε)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) :
    ∃ verifyM, ComputesByteVerifier
        (fun G a => verifyBatchMultiArityBoundedOf B.shards sep G init sys a)
        (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ attempt : A → Att,
          prob (fun out _ => out.2 = true ∧ BatchCoveredPruned B (attempt out.1) ∧
              ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
                BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l f
                (attempt out.1))
            (byteExperiment verifyM adv attempt) [] ≤
            err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q :=
  byteSoundnessMultiArity_of_link hlink _
    (fun Q => err128 (Q + B.shards * shardQueriesPrunedSponge sys B 32))
    fun _ _ _ hadv attempt => by
      have := soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced B s₀ sys hfri
        hfixed hheightOk hN hNp hC hZ hfslots hslots hwidth hadv attempt
      rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at this

/-- **Byte-level Johnson-regime `EP1` constraint soundness for
`FriParams.ultraCompact400KBZk` (`θ = 37 / 128`, `L = 10`)**, from the link:
error `err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q`. -/
theorem byteSoundnessJ_ultraCompact400KBZk
    (hlink : ByteLinkObligationMultiArity sep init s₀ sys hcap B fslots slots width Q' ε)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) :
    ∃ verifyM, ComputesByteVerifier
        (fun G a => verifyBatchMultiArityBoundedOf B.shards sep G init sys a)
        (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ attempt : A → Att,
          prob (fun out _ => out.2 = true ∧ BatchCoveredPruned B (attempt out.1) ∧
              ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
                BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l f
                (attempt out.1))
            (byteExperiment verifyM adv attempt) [] ≤
            err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q :=
  byteSoundnessMultiArity_of_link hlink _
    (fun Q => err128 (Q + B.shards * shardQueriesPrunedSponge sys B 32))
    fun _ _ _ hadv attempt => by
      have := soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk B s₀ sys hfri
        hfixed hheightOk hN hNp hC hZ hfslots hslots hwidth hadv attempt
      rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at this

/-- **Byte-level constraints and lookup balance with one witness for
`FriParams.compact400KBBalanced`**, from the link: error
`err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q`. -/
theorem byteSoundnessJBL_compact400KBBalanced
    (hlink : ByteLinkObligationMultiArity sep init s₀ sys hcap B fslots slots width Q' ε)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hone : sys.circuits.size = 1) (hplain : (sys.circuits.getD 0 default).LookupsPlain)
    (hshards : B.shards = 1)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) :
    ∃ verifyM, ComputesByteVerifier
        (fun G a => verifyBatchMultiArityBoundedOf B.shards sep G init sys a)
        (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ attempt : A → Att,
          prob (fun out _ => out.2 = true ∧ BatchCoveredPruned B (attempt out.1) ∧
              ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
                BatchViolatesBalancedTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l f
                (attempt out.1))
            (byteExperiment verifyM adv attempt) [] ≤
            err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q :=
  byteSoundnessMultiArity_of_link hlink _
    (fun Q => err128 (Q + B.shards * shardQueriesPrunedSponge sys B 32))
    fun _ _ _ hadv attempt => by
      have := soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced B s₀ sys
        hfri hone hplain hshards hfixed hheightOk hN hNp hC hZ hβ hγ hfslots hslots hwidth hadv
        attempt
      rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at this

/-- **Byte-level constraints and lookup balance with one witness for
`FriParams.ultraCompact400KBZk`**, from the link: error
`err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q`. -/
theorem byteSoundnessJBL_ultraCompact400KBZk
    (hlink : ByteLinkObligationMultiArity sep init s₀ sys hcap B fslots slots width Q' ε)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hone : sys.circuits.size = 1) (hplain : (sys.circuits.getD 0 default).LookupsPlain)
    (hshards : B.shards = 1)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) :
    ∃ verifyM, ComputesByteVerifier
        (fun G a => verifyBatchMultiArityBoundedOf B.shards sep G init sys a)
        (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ attempt : A → Att,
          prob (fun out _ => out.2 = true ∧ BatchCoveredPruned B (attempt out.1) ∧
              ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
                BatchViolatesBalancedTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l f
                (attempt out.1))
            (byteExperiment verifyM adv attempt) [] ≤
            err128 (Q' Q + B.shards * shardQueriesPrunedSponge sys B 32) + ε Q :=
  byteSoundnessMultiArity_of_link hlink _
    (fun Q => err128 (Q + B.shards * shardQueriesPrunedSponge sys B 32))
    fun _ _ _ hadv attempt => by
      have := soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk B s₀ sys
        hfri hone hplain hshards hfixed hheightOk hN hNp hC hZ hβ hγ hfslots hslots hwidth hadv
        attempt
      rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at this

end MultiArity

/-! ## `Profile.verifyBytes` -/

section VerifyBytes

/-- `Profile.verifyBytes` with keyed BLAKE3 answered by the oracle `G`: the
same decoding and preamble checks, and the STARK verifier against `G`
(`verifyBatchOf`, `verifyBatchMultiArityOf` at the `v6` batch keys). -/
def _root_.Cryptix.CertiFRI.Stark.Profile.verifyBytesOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  if P.zk then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeMessages messagesBytes,
            decodeBatch proofBytes with
          | some expected, some msgs, some b =>
            P.preambleOk sys b
              && (if P.multiArity then verifyBatchMultiArityOf .v6Batch G (v6BatchInit key) sys b
                else verifyBatchOf .v6Batch G (v6BatchInit key) sys b)
              && carriesStatement b expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false

/-- `verifyBytesOf` with the shape check `shapeOkWith qlog`. -/
def _root_.Cryptix.CertiFRI.Stark.Profile.verifyBytesOfWith (qlog : Stark.Circuit Goldilocks → ℕ) (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  if P.zk then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeMessages messagesBytes,
            decodeBatch proofBytes with
          | some expected, some msgs, some b =>
            P.preambleOk sys b
              && (if P.multiArity then verifyBatchMultiArityOfWith (qlog := qlog) .v6Batch G (v6BatchInit key) sys b
                else verifyBatchOfWith (qlog := qlog) .v6Batch G (v6BatchInit key) sys b)
              && carriesStatement b expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false

theorem _root_.Cryptix.CertiFRI.Stark.Profile.verifyBatch_eq_keyedDigest (P : Profile)
    (init : ChallengerState) (sys : System Goldilocks Digest) (b : Batch) :
    P.verifyBatch init sys b =
      if P.multiArity then verifyBatchMultiArityOf .v6Batch keyedDigest init sys b
      else verifyBatchOf .v6Batch keyedDigest init sys b := by
  unfold Profile.verifyBatch v6InputMmcs v6FriMmcs challenger3V6Batch
  rw [verifyBatchOf_keyedDigest, verifyBatchMultiArityOf_keyedDigest]

/-- **At the keyed BLAKE3 digest, the byte-level verifier of a profile is
`Profile.verifyBytes`.** -/
theorem _root_.Cryptix.CertiFRI.Stark.Profile.verifyBytesOf_keyedDigest (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesOf keyedDigest vkBytes claimsBytes messagesBytes proofBytes =
      P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes := by
  unfold Profile.verifyBytesOf Profile.verifyBytes
  simp only [Profile.verifyBatch_eq_keyedDigest]
  rcases decodeKey vkBytes with _ | key
  · rfl
  rcases hs : key.toSystem with _ | sys
  · simp only [hs]
  rcases decodeClaims claimsBytes with _ | e <;>
    rcases decodeMessages messagesBytes with _ | ms <;>
    rcases decodeBatch proofBytes with _ | b <;> simp only [hs]

/-- What acceptance by `verifyBytesOf P G` means: the inputs decode, the key
has the profile's parameters, the batch is within the bounds, and the bounded
byte-level verifier accepts it against `G`. -/
theorem _root_.Cryptix.CertiFRI.Stark.Profile.verifyBytesOf_accepts {P : Profile}
    {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.zk = false ∧ ∃ key sys expected msgs b,
      decodeKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs
        ∧ decodeBatch proofBytes = some b
        ∧ BatchCoveredPruned P.bounds.toBounds b
        ∧ (if P.multiArity
            then verifyBatchMultiArityBoundedOf P.bounds.shards .v6Batch G (v6BatchInit key) sys b
            else verifyBatchBoundedOf P.bounds.shards .v6Batch G (v6BatchInit key) sys b) = true
        ∧ batchClaims b = expected ∧ b.preamble.messages = msgs
        ∧ P.statementAdmitted sys expected msgs = true := by
  unfold Profile.verifyBytesOf at h
  cases hzk : P.zk
  · simp only [hzk, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    cases hk : decodeKey vkBytes with
    | none => simp only [hk] at h; exact absurd h Bool.false_ne_true
    | some key =>
      simp only [hk] at h
      cases hs : key.toSystem with
      | none => simp only [hs] at h; exact absurd h Bool.false_ne_true
      | some sys =>
        simp only [hs] at h
        by_cases hf : sys.fri = P.fri
        · simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte] at h
          cases hc : decodeClaims claimsBytes with
          | none => simp only [hc] at h; exact absurd h Bool.false_ne_true
          | some expected =>
            cases hms : decodeMessages messagesBytes with
            | none => simp only [hc, hms] at h; exact absurd h Bool.false_ne_true
            | some msgs =>
            cases hb : decodeBatch proofBytes with
            | none => simp only [hc, hms, hb] at h; exact absurd h Bool.false_ne_true
            | some b =>
              simp only [hc, hms, hb, carriesStatement, Bool.and_eq_true,
                decide_eq_true_eq] at h
              obtain ⟨⟨⟨hcov, hv⟩, hcl, hml⟩, hadm⟩ := h
              have hcv := Admissible.batchCoveredOk_sound (Profile.preambleOk_spec hcov).1
              have hsh : b.preamble.headers.size ≤ P.bounds.shards := hcv.shards
              refine ⟨key, sys, expected, msgs, b, rfl, hs, hf, rfl, rfl, rfl, hcv,
                ?_, hcl, hml, hadm⟩
              cases hm : P.multiArity
              · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hv ⊢
                simp [verifyBatchBoundedOf, hsh, hv]
              · simp only [hm, ↓reduceIte] at hv ⊢
                simp [verifyBatchMultiArityBoundedOf, hsh, hv]
        · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte] at h
          exact absurd h Bool.false_ne_true
  · simp only [hzk, ↓reduceIte] at h
    exact absurd h Bool.false_ne_true

/-- The batch a proof decodes to, or the empty batch. -/
def batchOf (proofBytes : ByteArray) : Batch :=
  (decodeBatch proofBytes).getD ⟨⟨#[], #[]⟩, #[]⟩

variable {s₀ : Digest} {fslots slots width : ℕ} {Q' : ℕ → ℕ} {ε : ℕ → ℝ}

/-- **Random-oracle soundness of `Profile.verifyBytes`, binary profiles, from
the link.** For a key that decodes to the system `sys`, a profile that folds by
two, and the link for the key's initial state: an adversary in the byte-level
experiment outputs claims, messages and a proof that `verifyBytesOf P G` accepts,
for an oracle `G` that agrees with the final log, while the decoded batch is bad for
every log, with probability at most `bound (Q' Q) + ε Q`, whenever every
field-level adversary meets `bound` (as the field-level theorems give). -/
theorem verifyBytes_soundness_of_link {P : Profile} {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hma : P.multiArity = false)
    (hlink : ByteLinkObligation .v6Batch (v6BatchInit key) s₀ sys P.bounds.toBounds fslots slots
      width Q' ε)
    (Bad : Log (IAns fslots slots width) → (∀ x, IAns fslots slots width x) → Att → Prop)
    (bound : ℕ → ℝ)
    (hideal : ∀ (A : Type) (adv' : OracleComp (IAns fslots slots width) A) (Q : ℕ),
      adv'.QueryBound Q → ∀ attempt : A → Att,
        prob (fun out l => ∃ f : ∀ x, IAns fslots slots width x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧ Bad l f (attempt out.1))
          (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds adv'
            attempt) [] ≤ bound Q) :
    ∃ verifyM, ComputesByteVerifier
        (fun G a => verifyBatchBoundedOf P.bounds.shards .v6Batch G (v6BatchInit key) sys a)
        (byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                  true) ∧
              ∀ (l' : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
                Bad l' f (batchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => batchOf (output a).2.2) [] ≤
            bound (Q' Q) + ε Q := by
  obtain ⟨verifyM, hv, hbound⟩ := byteSoundness_of_link hlink Bad bound hideal
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hbound A adv Q hadv _)
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  obtain ⟨-, key', sys', expected, -, b, hk', hs', -, -, -, hb, hcov, hver, -⟩ :=
    Profile.verifyBytesOf_accepts hacc
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  simp only [hma, Bool.false_eq_true, ↓reduceIte] at hver
  refine ⟨?_, hbo ▸ hcov, hbad⟩
  rw [byteExperiment_accepts hv adv _ hout G hG, hbo]
  exact hver

/-- **Random-oracle soundness of `Profile.verifyBytes`, multi-arity profiles,
from the link.** -/
theorem verifyBytes_soundness_of_link_multiArity {P : Profile} {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hma : P.multiArity = true) (hcap : 0 < sys.fri.maxLogArity)
    (hlink : ByteLinkObligationMultiArity .v6Batch (v6BatchInit key) s₀ sys hcap P.bounds.toBounds
      fslots slots width Q' ε)
    (Bad : Log (IAns fslots slots width) → (∀ x, IAns fslots slots width x) → Att → Prop)
    (bound : ℕ → ℝ)
    (hideal : ∀ (A : Type) (adv' : OracleComp (IAns fslots slots width) A) (Q : ℕ),
      adv'.QueryBound Q → ∀ attempt : A → Att,
        prob (fun out l => ∃ f : ∀ x, IAns fslots slots width x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) =
                true ∧
              BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧ Bad l f (attempt out.1))
          (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap P.bounds.toBounds
            adv' attempt) [] ≤ bound Q) :
    ∃ verifyM, ComputesByteVerifier
        (fun G a => verifyBatchMultiArityBoundedOf P.bounds.shards .v6Batch G (v6BatchInit key)
          sys a)
        (byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                  true) ∧
              ∀ (l' : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
                Bad l' f (batchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => batchOf (output a).2.2) [] ≤
            bound (Q' Q) + ε Q := by
  obtain ⟨verifyM, hv, hbound⟩ := byteSoundnessMultiArity_of_link hlink Bad bound hideal
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hbound A adv Q hadv _)
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  obtain ⟨-, key', sys', expected, -, b, hk', hs', -, -, -, hb, hcov, hver, -⟩ :=
    Profile.verifyBytesOf_accepts hacc
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  simp only [hma, ↓reduceIte] at hver
  refine ⟨?_, hbo ▸ hcov, hbad⟩
  rw [byteExperiment_accepts hv adv _ hout G hG, hbo]
  exact hver

end VerifyBytes

end Cryptix.CertiFRI.P3.ByteLinkSoundness
